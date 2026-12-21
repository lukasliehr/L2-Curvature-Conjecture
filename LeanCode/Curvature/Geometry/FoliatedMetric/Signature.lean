import Curvature.Geometry.FoliatedMetric.Metric

/-!
# Lorentz signature and the unit normal

For `st:geometry:normal-foliation` append the orthonormal spatial basis
to the unit time vector. The proof uses the actual spatial dimension
and retains the time slot as index zero.
-/

open Filter Set Module Manifold IsManifold Bundle TopologicalSpace
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.NormalFoliation.Data

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E] {I : Opens ℝ}
    (d : Data (E := E) I M)

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

def lapseValue (q : I × M) := d.n (q.1,q.2)

def timeField (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (q : I × M) : TangentSpace 𝓘(ℝ,ℝ × E) q := time E

def T (q : I × M) : TangentSpace A q := (d.lapseValue q)⁻¹ • timeField E q

theorem lapse_pos (q : I × M) : 0 < d.lapseValue q := d.positive q.1 q.1.property q.2

theorem time_time (q : I × M) : d.metric q (timeField E q) (timeField E q) = -(d.lapseValue q)^2 := by
  rw [metric_apply]
  simp [timeField,time,lapseValue]
  exact map_zero _

theorem normal_time (q : I × M) : d.metric q (d.T q) (timeField E q) = -d.lapseValue q := by
  rw [T,map_smul,smul_apply,smul_eq_mul,d.time_time]
  have := d.lapse_pos q
  field_simp

theorem unit (q : I × M) : d.metric q (d.T q) (d.T q) = -1 := by
  nth_rw 2 [T]
  rw [map_smul,smul_eq_mul,d.normal_time]
  have := d.lapse_pos q
  field_simp

theorem orthogonal (t : I) (x : M) (v : TangentSpace S x) :
    d.metric (t,x) (d.T (t,x)) (mfderiv S A (fun y => (t,y)) x v) = 0 := by
  rw [leaf_deriv,metric_apply]
  simp [T,timeField,time]
  change d.h t x ((d.lapseValue (t,x))⁻¹ • (0 : TangentSpace S x)) v = _
  rw [smul_zero,map_zero,zero_apply]

private theorem reindex_frame {W : Type*} [AddCommGroup W] [Module ℝ W]
    {m d : ℕ} (hm : 1 + d = m) (hm' : 0 < m)
    {G : LinearMap.BilinForm ℝ W} {b : Basis (Fin 1 ⊕ Fin d) ℝ W}
    (hb : Observer.LorentzFrame G b (Sum.inl 0)) :
    ∃ B : Basis (Fin m) ℝ W, Observer.LorentzFrame G B ⟨0,hm'⟩ := by
  let e := (finSumFinEquiv (m := 1) (n := d)).trans (finCongr hm)
  have he : e (Sum.inl 0) = ⟨0,hm'⟩ := rfl
  refine ⟨b.reindex e, fun i j => ?_⟩
  rw [Basis.reindex_apply,Basis.reindex_apply,hb,← he]
  simp [Equiv.symm_apply_eq]

include d in
theorem dimension_le : 2 ≤ finrank ℝ (ℝ × E) := by
  rw [finrank_prod, finrank_self]
  exact Nat.add_le_add_left d.dimension _

variable [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem product_frame (q : I × M) :
    ∃ b : Basis (Fin 1 ⊕ Fin (finrank ℝ E)) ℝ (TangentSpace A q),
      Observer.LorentzFrame (d.metric q).toBilinForm b (Sum.inl 0) := by
  obtain ⟨c,hc⟩ := (d.riemannian q.1 q.1.property).exists_ortho q.2
  let a := (Basis.singleton (Fin 1) ℝ).unitsSMul
    (fun _ => Units.mk0 (d.lapseValue q)⁻¹ (inv_ne_zero (d.lapse_pos q).ne'))
  have ha (i : Fin 1) : a i = (d.lapseValue q)⁻¹ := by
    rw [show a = _ from rfl, Basis.unitsSMul_apply,Basis.singleton_apply]
    exact mul_one _
  let b : Basis (Fin 1 ⊕ Fin (finrank ℝ E)) ℝ (TangentSpace A q) := a.prod c
  have ht (i : Fin 1) : b (Sum.inl i) = d.T q := by
    change (a.prod c) (Sum.inl i) = _
    rw [Basis.prod_apply]
    change (a i, (0 : TangentSpace S q.2)) = _
    rw [ha,T,timeField,time]
    change ((d.lapseValue q)⁻¹, (0 : TangentSpace S q.2)) =
      ((d.lapseValue q)⁻¹ * 1, (d.lapseValue q)⁻¹ • (0 : TangentSpace S q.2))
    rw [mul_one,smul_zero]
  have hv (i) : b (Sum.inr i) = ((0:ℝ),c i) := by
    change (a.prod c) (Sum.inr i) = _
    rw [Basis.prod_apply]
    rfl
  have hz (i) : d.metric q (d.T q) (b (Sum.inr i)) = 0 := by
    rw [hv]
    have he := d.orthogonal q.1 q.2 (c i)
    rw [leaf_deriv] at he
    exact he
  refine ⟨b,fun i j => ?_⟩
  change d.metric q (b i) (b j) = _
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [ht,d.unit,Subsingleton.elim i j,Subsingleton.elim j (0:Fin 1)]
    | inr j => simp [ht,hz]
  | inr i =>
    cases j with
    | inl j => rw [d.metric_symm]; simp [ht,hz]
    | inr j =>
      have he : d.h q.1 q.2 (c i) (c j) = if i = j then 1 else 0 := hc i j
      rw [metric_apply]
      simp [hv,he]


theorem lorentzian : IsLorentzian A d.metric := by
  refine ⟨d.smooth,d.dimension_le,fun q => ?_⟩
  obtain ⟨b,hb⟩ := d.product_frame q
  exact reindex_frame (by rw [finrank_prod,finrank_self]) _ hb

end Curvature.NormalFoliation.Data
