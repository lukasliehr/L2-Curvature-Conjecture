import Curvature.Bel.ObserverFrame

/-!
# Causal direction from one unit observer

Lemma 19.38 (`st:fd021-1:causal-direction`). A nonzero causal vector
cannot be orthogonal to a timelike vector. Hence the pairing has
constant sign on the connected future timelike cone.
-/

open Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
    {g : BilinearField I M} {p : M} {X T : TangentSpace I p}

theorem Causal.nonzero_pairing (h : Causal g X) (hg : IsLorentzian I g)
    (ht : Timelike g T) : g p X T ≠ 0 := by
  intro he
  let r := Real.sqrt (-g p T T)
  have ht' : g p T T < 0 := ht
  have hu : g p (r⁻¹ • T) (r⁻¹ • T) = -1 := by
    have hr : r ^ 2 = -g p T T := Real.sq_sqrt (neg_nonneg.mpr ht'.le)
    rw [map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
      inv_pow,hr,inv_neg,neg_mul,inv_mul_cancel₀ ht'.ne]
  have hp := hg.observer_positive hu h.1
  simp only [Observer.form_apply,ContinuousLinearMap.toBilinForm_apply,map_smul,he,smul_zero,
    mul_zero,add_zero] at hp
  exact hp.not_ge h.2

omit [FiniteDimensional ℝ E] in
theorem Causal.neg (h : Causal g X) : Causal g (-X) := by
  exact ⟨neg_ne_zero.mpr h.1,by simpa using h.2⟩

variable [IsManifold I ∞ M] {o : DivCurl.TimeOrientation I g}

theorem Causal.future (h : Causal g X) (hg : IsLorentzian I g)
    (ht : FutureUnit o T) (hn : -g p X T > 0) : FutureCausal o X := by
  have hp : IsPreconnected {Y | o.future p Y} := by
    obtain ⟨_,_,_,he⟩ := future_component hg o p
    rw [he]
    exact isPreconnected_connectedComponentIn
  obtain ⟨_,_,href⟩ := unit_reference o p
  refine ⟨h,fun Y hy => ?_⟩
  exact hp.gt_of_ne (g p X).continuous.continuousOn
    (fun Z hz => h.nonzero_pairing hg ((href Z).mp hz).1)
    ⟨T,ht.1,neg_pos.mp hn⟩ hy.1

theorem causal_direction (hg : IsLorentzian I g) (ht : FutureUnit o T) (h : Causal g X) :
    (-g p X T > 0 → FutureCausal o X) ∧ (-g p X T < 0 → FutureCausal o (-X)) := by
  refine ⟨h.future hg ht,fun hx => h.neg.future hg ht ?_⟩
  rw [map_neg,neg_apply,neg_neg]
  exact neg_lt_zero.mp hx

end Curvature.Bel
