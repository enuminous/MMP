import Lean
import Lean.Elab.Tactic.Omega

/-!
MMP-001A — Representation sufficiency and the fiber obstruction.
Conceptual origin: A. Beth Jones / TGS:ATE (Representation Trap).
Formalization: candidate for Matthew Chenoweth Wright / Monolithic LLC.
Source: Millennium Prize Packet, 2026-12-01, sections 3 and 10.
Target: Lean 4.19.0, core only. Kernel replay not yet performed.
No claim about the physical validity of ORION or any Millennium Prize problem.
-/

set_option autoImplicit false

namespace MMP001A

universe u v w t
variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type t}

/-- A rendering is sufficient for a task when the task is constant on its fibers. -/
def FiberConstant (p : X → Y) (f : X → Z) : Prop :=
  ∀ x x' : X, p x = p x' → f x = f x'

/-- The actual observations, as opposed to the entire declared codomain. -/
def Image (p : X → Y) := { y : Y // ∃ x : X, p x = y }

def imagePoint (p : X → Y) (x : X) : Image p :=
  ⟨p x, ⟨x, rfl⟩⟩

/-- Any decoder implies fiber constancy. -/
theorem factor_implies_fiber (p : X → Y) (f : X → Z)
    (g : Y → Z) (hg : ∀ x, g (p x) = f x) : FiberConstant p f := by
  intro x x' h
  exact (hg x).symm.trans ((congrArg g h).trans (hg x'))

/-- Choose a representative of an observed fiber. Choice is explicit. -/
noncomputable def imageDecoder (p : X → Y) (f : X → Z) : Image p → Z :=
  fun y => f (Classical.choose y.property)

/-- Under fiber constancy, the representative chosen makes no difference. -/
theorem imageDecoder_spec (p : X → Y) (f : X → Z)
    (hf : FiberConstant p f) (x : X) :
    imageDecoder p f (imagePoint p x) = f x := by
  change f (Classical.choose ((imagePoint p x).property)) = f x
  exact hf _ _ (Classical.choose_spec ((imagePoint p x).property))

/-- The induced decoder is unique on the actual observations. -/
theorem imageDecoder_unique (p : X → Y) (f : X → Z)
    (hf : FiberConstant p f) (g : Image p → Z)
    (hg : ∀ x, g (imagePoint p x) = f x) : g = imageDecoder p f := by
  funext y
  obtain ⟨x, hx⟩ := y.property
  have hxy : imagePoint p x = y := Subtype.ext hx
  calc
    g y = g (imagePoint p x) := congrArg g hxy.symm
    _ = f x := hg x
    _ = imageDecoder p f (imagePoint p x) := (imageDecoder_spec p f hf x).symm
    _ = imageDecoder p f y := congrArg (imageDecoder p f) hxy

/-- Proposition 1, strongest unconditional form: existence and uniqueness on im(p). -/
theorem representation_iff (p : X → Y) (f : X → Z) :
    (∃ g : Image p → Z, (∀ x, g (imagePoint p x) = f x) ∧
      (∀ g' : Image p → Z, (∀ x, g' (imagePoint p x) = f x) → g' = g))
      ↔ FiberConstant p f := by
  constructor
  · intro hex
    obtain ⟨g, hg, _⟩ := hex
    intro x x' h
    have h' : imagePoint p x = imagePoint p x' := Subtype.ext h
    exact (hg x).symm.trans ((congrArg g h').trans (hg x'))
  · intro hf
    exact ⟨imageDecoder p f, imageDecoder_spec p f hf,
      fun g hg => imageDecoder_unique p f hf g hg⟩

/-- A decoder on all of Y exists when a default value is available. -/
theorem total_factor_iff (p : X → Y) (f : X → Z) (z0 : Z) :
    (∃ g : Y → Z, ∀ x, g (p x) = f x) ↔ FiberConstant p f := by
  constructor
  · intro hex
    obtain ⟨g, hg⟩ := hex
    exact factor_implies_fiber p f g hg
  · intro hf
    classical
    have h : ∀ y : Y, ∃ z : Z, ∀ x : X, p x = y → f x = z := by
      intro y
      by_cases hp : ∃ x : X, p x = y
      · obtain ⟨x0, hx0⟩ := hp
        exact ⟨f x0, fun x hx => hf x x0 (hx.trans hx0.symm)⟩
      · exact ⟨z0, fun x hx => False.elim (hp ⟨x, hx⟩)⟩
    refine ⟨fun y => Classical.choose (h y), ?_⟩
    intro x
    exact (Classical.choose_spec (h (p x)) x rfl).symm

/-- Surjectivity removes the need for an arbitrary default. -/
theorem total_factor_iff_surjective (p : X → Y) (f : X → Z)
    (hs : ∀ y : Y, ∃ x : X, p x = y) :
    (∃ g : Y → Z, ∀ x, g (p x) = f x) ↔ FiberConstant p f := by
  constructor
  · intro hex
    obtain ⟨g, hg⟩ := hex
    exact factor_implies_fiber p f g hg
  · intro hf
    refine ⟨fun y => f (Classical.choose (hs y)), ?_⟩
    intro x
    exact hf _ _ (Classical.choose_spec (hs (p x)))

/-- Exact total-codomain condition, including empty types. -/
theorem total_factor_iff_exact (p : X → Y) (f : X → Z) :
    (∃ g : Y → Z, ∀ x, g (p x) = f x) ↔
      FiberConstant p f ∧ (Nonempty Z ∨ ∀ y : Y, ∃ x : X, p x = y) := by
  constructor
  · intro hex
    obtain ⟨g, hg⟩ := hex
    refine ⟨factor_implies_fiber p f g hg, ?_⟩
    classical
    by_cases hz : Nonempty Z
    · exact Or.inl hz
    · exact Or.inr (fun y => False.elim (hz ⟨g y⟩))
  · intro h
    obtain ⟨hf, hz⟩ := h
    cases hz with
    | inl hz =>
      obtain ⟨z0⟩ := hz
      exact (total_factor_iff p f z0).mpr hf
    | inr hs => exact (total_factor_iff_surjective p f hs).mpr hf

/-- One collision with different target values rules out all exact decoders. -/
theorem collision_obstruction (p : X → Y) (f : X → Z)
    (x x' : X) (hp : p x = p x') (hf : f x ≠ f x') :
    ¬ (∃ g : Y → Z, ∀ a, g (p a) = f a) := by
  intro hex
  obtain ⟨g, hg⟩ := hex
  exact hf (factor_implies_fiber p f g hg x x' hp)

/-- The same obstruction holds even if the decoder is restricted to im(p). -/
theorem image_collision_obstruction (p : X → Y) (f : X → Z)
    (x x' : X) (hp : p x = p x') (hf : f x ≠ f x') :
    ¬ (∃ g : Image p → Z, ∀ a, g (imagePoint p a) = f a) := by
  intro hex
  obtain ⟨g, hg⟩ := hex
  have h : imagePoint p x = imagePoint p x' := Subtype.ext hp
  exact hf ((hg x).symm.trans ((congrArg g h).trans (hg x')))

/-- Refining a sufficient representation cannot destroy sufficiency. -/
theorem refinement_preserves_sufficiency (p : X → Y) (q : X → W)
    (r : W → Y) (hr : ∀ x, p x = r (q x))
    (hf : FiberConstant p f) : FiberConstant q f := by
  intro x x' h
  apply hf x x'
  calc
    p x = r (q x) := hr x
    _ = r (q x') := congrArg r h
    _ = p x' := (hr x').symm

/-- If the full state can be recovered, the rendering distinguishes every state. -/
theorem recovery_implies_injective (p : X → Y) (g : Y → X)
    (hg : ∀ x, g (p x) = x) : ∀ x x', p x = p x' → x = x' := by
  exact factor_implies_fiber p (fun x => x) g hg

/-- Exact deterministic coarse dynamics require equal observed successors on fibers. -/
theorem coarse_dynamics_iff (p : X → Y) (step : X → X) (y0 : Y) :
    (∃ g : Y → Y, ∀ x, g (p x) = p (step x)) ↔
      (∀ x x' : X, p x = p x' → p (step x) = p (step x')) :=
  total_factor_iff p (fun x => p (step x)) y0

/-!
## SD-001B preflight (not a derivation of tetrahedral geometry)
Interpretation: three independent four-way choices; a separate global breath mode.
Alternative coupling or independence assumptions require a revised specification.
-/

abbrev ValveConfig := Fin 4 × Fin 4 × Fin 4
abbrev BreathMode := Fin 3
abbrev AugmentedState := ValveConfig × BreathMode

def inhale : BreathMode := 0
def exhale : BreathMode := 1
def hold : BreathMode := 2

/-- Explicit base-four encoding: 64 configurations. -/
def encodeValve (v : ValveConfig) : Fin 64 :=
  ⟨16 * v.1.val + 4 * v.2.1.val + v.2.2.val, by
    have ha := v.1.isLt
    have hb := v.2.1.isLt
    have hc := v.2.2.isLt
    omega⟩

def decodeValve (n : Fin 64) : ValveConfig :=
  (⟨n.val / 16, by have hn := n.isLt; omega⟩,
   ⟨(n.val % 16) / 4, by omega⟩,
   ⟨n.val % 4, by omega⟩)

/-- The encodings are inverse, giving a bijection with Fin 64. -/
theorem decode_encodeValve (v : ValveConfig) : decodeValve (encodeValve v) = v := by
  rcases v with ⟨a, b, c⟩
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  apply Prod.ext
  · apply Fin.ext
    change (16 * a.val + 4 * b.val + c.val) / 16 = a.val
    omega
  · apply Prod.ext
    · apply Fin.ext
      change ((16 * a.val + 4 * b.val + c.val) % 16) / 4 = b.val
      omega
    · apply Fin.ext
      change (16 * a.val + 4 * b.val + c.val) % 4 = c.val
      omega

theorem encode_decodeValve (n : Fin 64) : encodeValve (decodeValve n) = n := by
  apply Fin.ext
  change 16 * (n.val / 16) + 4 * ((n.val % 16) / 4) + n.val % 4 = n.val
  omega

/-- Separate global breath mode produces 192 augmented states. -/
def encodeAugmented (a : AugmentedState) : Fin 192 :=
  ⟨3 * (encodeValve a.1).val + a.2.val, by
    have hv := (encodeValve a.1).isLt
    have hm := a.2.isLt
    omega⟩

def augmentedValveIndex (n : Fin 192) : Fin 64 :=
  ⟨n.val / 3, by have hn := n.isLt; omega⟩

def augmentedMode (n : Fin 192) : BreathMode :=
  ⟨n.val % 3, by omega⟩

def decodeAugmented (n : Fin 192) : AugmentedState :=
  (decodeValve (augmentedValveIndex n), augmentedMode n)

theorem decode_encodeAugmented (a : AugmentedState) :
    decodeAugmented (encodeAugmented a) = a := by
  rcases a with ⟨v, m⟩
  have hm := m.isLt
  have hi : augmentedValveIndex (encodeAugmented (v, m)) = encodeValve v := by
    apply Fin.ext
    change (3 * (encodeValve v).val + m.val) / 3 = (encodeValve v).val
    omega
  have hb : augmentedMode (encodeAugmented (v, m)) = m := by
    apply Fin.ext
    change (3 * (encodeValve v).val + m.val) % 3 = m.val
    omega
  change (decodeValve (augmentedValveIndex (encodeAugmented (v, m))),
    augmentedMode (encodeAugmented (v, m))) = (v, m)
  rw [hi, decode_encodeValve, hb]

theorem encode_decodeAugmented (n : Fin 192) :
    encodeAugmented (decodeAugmented n) = n := by
  apply Fin.ext
  change 3 * (encodeValve (decodeValve (augmentedValveIndex n))).val +
    (augmentedMode n).val = n.val
  rw [encode_decodeValve]
  change 3 * (n.val / 3) + n.val % 3 = n.val
  omega

def forgetBreath (a : AugmentedState) : ValveConfig := a.1
def breathOf (a : AugmentedState) : BreathMode := a.2

/-- Forgetting the breath mode creates a task-specific Representation Trap. -/
theorem forgetBreath_obstruction :
    ¬ (∃ g : ValveConfig → BreathMode, ∀ a, g (forgetBreath a) = breathOf a) := by
  let v : ValveConfig := (0, 0, 0)
  exact collision_obstruction forgetBreath breathOf (v, inhale) (v, exhale)
    rfl (by decide)

/-- By contrast, the valve configuration is perfectly recoverable from that view. -/
theorem valve_task_sufficient : FiberConstant forgetBreath forgetBreath := by
  intro a b h
  exact h

end MMP001A

-- Replay must inspect the actual dependency lists, not just the absence of holes.
#print axioms MMP001A.representation_iff
#print axioms MMP001A.total_factor_iff_exact
#print axioms MMP001A.collision_obstruction
#print axioms MMP001A.image_collision_obstruction
#print axioms MMP001A.refinement_preserves_sufficiency
#print axioms MMP001A.coarse_dynamics_iff
#print axioms MMP001A.decode_encodeValve
#print axioms MMP001A.encode_decodeValve
#print axioms MMP001A.decode_encodeAugmented
#print axioms MMP001A.encode_decodeAugmented
#print axioms MMP001A.forgetBreath_obstruction
