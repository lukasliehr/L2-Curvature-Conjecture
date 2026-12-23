import Curvature.Terminal.UnitSystem.InitialSizes

/-!
# The cap bounds of a normalized input

Item (1) of `terminal:bounds`, as `st:fd190-3:initial` supplies it. The
majorants of a joined pair are the sizes of its scaled datum. They do not
depend on the admissible input which gives the pair. For `c_* ≤ 1/2` the
input domain satisfies `d_e ≤ η/2`, so the constants `b_p`, `L_p` can be
chosen before the size, the normalized input and the joined pair.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open Extension.Classical (Choices Setup ReferenceData matrixField)
open Extension.Classical.Final (metricField)
open Extension.DatumNorms (extensionSize datumSize)
open Registration (NormalizedInput joined Sharp.metric Sharp.second Sharp.forwardSecond Sharp.Valid)
local notation "I" => 𝓘(ℝ,X)

section Transport

variable {c : Choices} {s : Setup c} {D D' : ReferenceData s}

theorem scaled_congr (h : joined D = joined D') :
    Sharp.metric D' = Sharp.metric D ∧ Sharp.second D' = Sharp.second D := by
  have hg : D'.g = D.g := (congrArg Prod.fst h).symm
  have hk : D'.k = D.k := (congrArg Prod.snd h).symm
  constructor
  · funext x
    change metricField D'.g ((4:ℝ) • x) = metricField D.g ((4:ℝ) • x)
    rw [hg]
  · funext x
    change (4:ℝ) • metricField D'.k ((4:ℝ) • x) = (4:ℝ) • metricField D.k ((4:ℝ) • x)
    rw [hk]

private theorem size_transport {a a' b b' : BilinearField I X} (ha : IsRiemannian I a)
    (ha' : IsRiemannian I a') (hb : Coarea.RegularTensor I Initial.basis ∞ (Tensor.ofFormField b))
    (hb' : Coarea.RegularTensor I Initial.basis ∞ (Tensor.ofFormField b')) (e : a' = a)
    (e' : b' = b) (n : ℕ) : ha'.intrinsicSize hb' n = ha.intrinsicSize hb n := by
  subst e e'
  rfl

/-- The sizes of a scaled datum with the standard Borel sets of `ℝ³`. -/
theorem valid_size (V : Sharp.Valid D false)
    (hk : Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField (Sharp.second D)) univ) (n : ℕ) :
    V.datum.P n = V.riemannian.intrinsicSize hk.coarea n :=
  (size_borel V.riemannian hk.coarea n).symm

theorem valid_regular (V : Sharp.Valid D false) :
    Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField (Sharp.second D)) univ :=
  V.datum.k_regular

private theorem valid_exists (V : Sharp.Valid D false) {a k : BilinearField I X}
    (ha : a = Sharp.metric D) (hk : k = Sharp.forwardSecond D false) :
    ∃ r : IsRiemannian I a, r.LengthComplete ∧ Atlas.SmoothEntries Initial.basis k ∧
      (∀ x u v, k x u v = k x v u) ∧ Initial.Constraints r k := by
  subst ha hk
  exact ⟨V.riemannian,V.complete,V.regular,V.symmetric,V.constraints⟩

/-- The scaled datum depends on the joined pair only. -/
theorem valid_transport (h : joined D = joined D') (V : Sharp.Valid D false) :
    ∃ V' : Sharp.Valid D' false, ∀ n, V'.datum.P n = V.datum.P n := by
  obtain ⟨hm,hs⟩ := scaled_congr h
  obtain ⟨r,h₁,h₂,h₃,h₄⟩ := valid_exists V hm
    (show Sharp.forwardSecond D' false = Sharp.forwardSecond D false from hs)
  refine ⟨⟨r,h₁,h₂,h₃,h₄⟩,fun n => ?_⟩
  generalize (⟨r,h₁,h₂,h₃,h₄⟩ : Sharp.Valid D' false) = V'
  rw [valid_size V' (valid_regular V'),valid_size V (valid_regular V)]
  exact size_transport _ _ _ _ hm hs n

end Transport

universe u v m n f l

section Domain

variable {c : Choices} {s : Setup c} {cStar Cext M η : ℝ}
    (A : NormalizedInput.{u,v} s cStar Cext M η) (z : Domain s cStar η)

/-- The majorants of the definition are the sizes of the scaled datum. -/
theorem majorant_eq : majorant A z = initialSize (sharpData A z) η := rfl

include A in
/-- On the input domain with `c_* ≤ 1/2` the selected pair has `d_e ≤ η/2`. -/
theorem domain_small (hc : cStar ≤ 1/2) {D : ReferenceData s} (hD : joined D = z.val) :
    datumSize extensionSize (matrixField D.g) (matrixField D.k) 0 ≤ ENNReal.ofReal (η/2) := by
  rw [joined_size,hD]
  refine z.property.2.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [A.size.1]

/-- All majorants are finite, for every joined pair of the domain. -/
theorem majorant_finite (hc : cStar ≤ 1/2) (j : ℕ) : majorant A z j < ⊤ := by
  have hη := A.size
  have hd := domain_small A z hc (Domain.joined_selected z)
  have h₂ := (scaled_low hη.1.le hd).trans
    (ENNReal.ofReal_le_ofReal (by linarith [hη.2] : 2*η ≤ 2))
  rw [majorant_eq]
  exact (initialSize_le _ _ j).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top,(scaled_budget (sharp_valid A z) h₂ j).2⟩)

end Domain

/-- Item (1) of `terminal:bounds`. The constants depend on the extension
choices and the order only. They are chosen before `η`, the normalized
input, the joined pair and the harmonic datum. -/
theorem cap_item {c : Choices} (s : Setup c) : ∃ b L : ℕ → ℝ, (∀ p, 1 ≤ b p) ∧ (∀ p, 1 ≤ L p) ∧
    ∀ {cStar Cext M η : ℝ} (A : NormalizedInput.{u,v} s cStar Cext M η), cStar ≤ 1/2 →
      η ≤ min 1 (min ellipticThreshold (s.δ_star/2)) →
      (∀ z : Domain s cStar η, ∀ j, majorant A z j < ⊤) ∧
        CapBounds.{u,v,m,n,f,l} A b L := by
  have hex (p : ℕ) : ∃ B : ℝ × ℝ, 1 ≤ B.1 ∧ 1 ≤ B.2 ∧ ∀ hp : 1 ≤ p,
      B = ⟨(initial_sizes.{f,l,m,n} s p hp).choose,
        (initial_sizes.{f,l,m,n} s p hp).choose_spec.choose⟩ := by
    by_cases hp : 1 ≤ p
    · exact ⟨((initial_sizes.{f,l,m,n} s p hp).choose,
        (initial_sizes.{f,l,m,n} s p hp).choose_spec.choose),
        (initial_sizes.{f,l,m,n} s p hp).choose_spec.choose_spec.1,
        (initial_sizes.{f,l,m,n} s p hp).choose_spec.choose_spec.2.1,fun _ => rfl⟩
    · exact ⟨(1,1),le_rfl,le_rfl,fun h => (hp h).elim⟩
  choose B hb hL hB using hex
  refine ⟨fun p => (B p).1,fun p => (B p).2,hb,hL,fun {cStar Cext M η} A hc hη =>
    ⟨fun z j => majorant_finite A z hc j,?_⟩⟩
  intro Y N F K _ _ _ _ _ _ _ _ J _ _ _ _ _ _ g j T o h χ p Z z hP
  obtain ⟨D,hD,hg,hk⟩ := hP
  obtain ⟨V,hV⟩ := valid_transport ((Domain.joined_selected z).trans hD.symm) (sharp_valid A z)
  have hp := Z.positive_order
  have hm : majorant A z = initialSize V.datum η := by
    rw [majorant_eq]
    funext i
    unfold initialSize
    split
    · rfl
    · exact congrArg (ENNReal.ofReal η + ·) (hV i).symm
  have hh := (initial_sizes.{f,l,m,n} s p hp).choose_spec.choose_spec.2.2 Z hη D hg hk
    (domain_small A z hc hD) V
  have hBp := hB p hp
  change majorant A z p ≤ ENNReal.ofReal (B p).1 * (jetSize h χ p + ENNReal.ofReal η) ∧
    ProductBound (majorant A z) (B p).2 η p
  rw [hm,hBp]
  exact ⟨hh.2.2.1,hh.2.2.2⟩

end Curvature.Terminal.UnitSystem
