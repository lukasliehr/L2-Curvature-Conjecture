import Curvature.Connection.Temporal.ProductLeaf
import Curvature.Elliptic.ScalarChart.Coefficients.Derivative
import Curvature.Elliptic.ScalarChart.Coefficients.Frame

/-!
# Coordinate matrices of a normal product

For `st:fd040-2:chart-operator`. The matrix `g_{αβ}` of the spatial metric, its inverse `G`, the
density `ρ = √det g` and the matrix of the frame are smooth on `Ω`. The second form is
`k(v,w) = -(2n)⁻¹ ∂_t h(v,w)`. Together with `tr_g k = 0` this gives `∂_t G = 2n G k G` and
`∂_t ρ = 0`.
-/

open Filter Module Set Manifold IsManifold Matrix
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal

open Harmonic (X)
open Chart (Form)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Sobolev (axis)

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- The matrix of a form in the Cartesian basis. -/
def entriesL : Form X →L[ℝ] Mat₃ := LinearMap.toContinuousLinearMap
  { toFun := fun B => Matrix.of fun i j => B (axis i) (axis j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem entriesL_apply (B : Form X) (i j : Fin 3) : entriesL B i j = B (axis i) (axis j) := rfl

theorem entries_form (B : Form X) (u v : X) : B u v = u.ofLp ⬝ᵥ entriesL B *ᵥ v.ofLp := by
  have h₁ : B u v = ∑ i, u i * B (axis i) v := by
    have h := congrArg (fun y => B y v) (Sobolev.sum_coord_axis u).symm
    simpa only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] using h
  have h₂ (i : Fin 3) : B (axis i) v = ∑ j, B (axis i) (axis j) * v j := by
    have h := congrArg (B (axis i)) (Sobolev.sum_coord_axis v).symm
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact h.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  rw [h₁]
  exact Finset.sum_congr rfl fun i _ => congrArg (u i * ·) (h₂ i)

theorem det_smooth : ContDiff ℝ ∞ fun A : Mat₃ => A.det := by
  have h (i j : Fin 3) : ContDiff ℝ ∞ fun A : Mat₃ => A i j :=
    (RicciCoordinates.coord i j).contDiff
  simp only [Matrix.det_fin_three]
  exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1)) |>.sub (((h 0 2).mul (h 1 1)).mul (h 2 0))

theorem det_open : IsOpen {A : Mat₃ | 0 < A.det} :=
  isOpen_Ioi.preimage det_smooth.continuous

theorem inverse_smooth : ContDiffOn ℝ ∞ (fun A : Mat₃ => A⁻¹) {A | 0 < A.det} := by
  refine det_open.contDiffOn_iff.mpr fun {A} hA => ?_
  have hu : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hA))
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact contDiffAt_ringInverse ℝ hu.unit

theorem root_smooth : ContDiffOn ℝ ∞ (fun A : Mat₃ => √A.det) {A | 0 < A.det} :=
  det_smooth.contDiffOn.sqrt fun _ hA => ne_of_gt hA

namespace ProductChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {Ω : Set Event} (P : ProductChart C Ω)

/-- The coordinate matrix `g_{αβ}`. -/
def gram (z : Event) : Mat₃ := entriesL (P.h z)

/-- The inverse matrix `G^{αβ}`. -/
def inv (z : Event) : Mat₃ := (P.gram z)⁻¹

/-- The density `√det g`. -/
def ρ (z : Event) : ℝ := √(P.gram z).det

/-- The matrix of the frame with `e_j` in column j. -/
def columns (z : Event) : Mat₃ := Matrix.of fun a j => P.frame j z a

theorem columns_conj (B : Form X) (z : Event) (i j : Fin 3) :
    ((P.columns z)ᵀ * entriesL B * P.columns z) i j = B (P.frame i z) (P.frame j z) := by
  rw [entries_form,Matrix.mul_assoc]
  rfl

section Pointwise

variable {z : Event} (hz : z ∈ Ω)
include hz

theorem gram_symm : (P.gram z).IsSymm := by
  ext i j
  exact P.h_symm hz _ _

theorem gram_posDef : (P.gram z).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (P.gram_symm hz))
    fun v hv => ?_
  have hw : (WithLp.toLp 2 v : X) ≠ 0 := fun he => hv (congrArg WithLp.ofLp he)
  have h := P.h_pos hz _ hw
  rw [entries_form] at h
  rwa [star_trivial]

theorem det_pos : 0 < (P.gram z).det := (P.gram_posDef hz).det_pos

theorem ρ_pos : 0 < P.ρ z := Real.sqrt_pos.mpr (P.det_pos hz)

theorem columns_ortho : (P.columns z)ᵀ * P.gram z * P.columns z = 1 := by
  obtain ⟨p,rfl⟩ := P.exists_point hz
  ext i j
  rw [gram,P.columns_conj,P.frame_gram,Matrix.one_apply]

theorem columns_inverse : P.columns z * (P.columns z)ᵀ = P.inv z :=
  Elliptic.ScalarChart.frame_inverse (P.columns_ortho hz)

theorem inv_symm : (P.inv z).IsSymm := (P.gram_symm hz).inv

theorem gram_has : HasFDerivWithinAt P.gram (entriesL.comp (P.dh z)) Ω z :=
  entriesL.hasFDerivAt.comp_hasFDerivWithinAt z (P.smooth_h.has hz)

end Pointwise

theorem gram_smooth : ChartSmooth Ω P.gram := P.smooth_h.map entriesL.contDiff

theorem inv_smooth : ChartSmooth Ω P.inv :=
  P.gram_smooth.mapOn det_open inverse_smooth fun _ hz => P.det_pos hz

theorem ρ_smooth : ChartSmooth Ω P.ρ :=
  P.gram_smooth.mapOn det_open root_smooth fun _ hz => P.det_pos hz

theorem columns_smooth : ChartSmooth Ω P.columns := by
  let L : (Fin 3 → X) →ₗ[ℝ] Mat₃ :=
    { toFun := fun f => Matrix.of fun a j => f j a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : ChartSmooth Ω fun z j => P.frame j z := by
    have hs (j : Fin 3) := (P.smooth_frame j).map
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => X) j).contDiff
    refine (ChartSmooth.sum Finset.univ fun j _ => hs j).congr fun z _ => ?_
    exact (Finset.univ_sum_single fun j => P.frame j z).symm
  exact h.map L.toContinuousLinearMap.contDiff

/-- The second form in the coordinates. -/
theorem second_eq (p : M) (v w : X) : C.second p (P.pull (fun _ => ((0:ℝ),v)) p)
    (P.pull (fun _ => ((0:ℝ),w)) p) =
      -(2 * P.n (P.map p))⁻¹ * P.dh (P.map p) ((1:ℝ),(0:X)) v w := by
  have hm := P.mem p
  have hF : ChartSmooth Ω fun z => ((P.n z)⁻¹,(0:X)) :=
    (P.smooth_n.inv fun z hz => (P.n_pos hz).ne').pair (.const 0)
  have h := P.derivative_pull hF p (P.pull (fun _ => ((0:ℝ),v)) p)
    (P.pull (fun _ => ((0:ℝ),w)) p)
  have hd : (fderivWithin ℝ (fun z => ((P.n z)⁻¹,(0:X))) Ω (P.map p) ((0:ℝ),v)).2 = 0 := by
    have h₁ := ((P.smooth_n.inv fun z hz => (P.n_pos hz).ne').has hm).prodMk
      (hasFDerivWithinAt_const (0:X) (P.map p) Ω)
    rw [h₁.fderivWithin (P.unique _ hm)]
    rfl
  have ht : P.dh (P.map p) ((P.n (P.map p))⁻¹,(0:X)) v w =
      (P.n (P.map p))⁻¹ * P.dh (P.map p) ((1:ℝ),(0:X)) v w := by
    rw [show ((P.n (P.map p))⁻¹,(0:X)) = (P.n (P.map p))⁻¹ • ((1:ℝ),(0:X)) from
      Prod.ext (mul_one _).symm (smul_zero _).symm,map_smul]
    rfl
  rw [P.dι_pull,P.dι_pull,P.form_apply,hd,koszul] at h
  simp only [map_zero,mul_zero,zero_mul,add_zero,zero_add,sub_zero,_root_.zero_apply,ht] at h
  change -g p (C.metric.vectorDerivative (normal I g t) p _) _ = _
  rw [← C.e_zero,P.e_zero_eq,h,mul_inv]
  ring

/-- The matrix `k(∂_α,∂_β)`. -/
def curv (p : M) : Mat₃ := Matrix.of fun α β =>
  C.second p (P.pull (fun _ => ((0:ℝ),axis α)) p) (P.pull (fun _ => ((0:ℝ),axis β)) p)

theorem curv_eq (p : M) : P.curv p =
    -(2 * P.n (P.map p))⁻¹ • entriesL (P.dh (P.map p) ((1:ℝ),(0:X))) := by
  ext α β
  exact P.second_eq p _ _

theorem gram_time (p : M) : entriesL (P.dh (P.map p) ((1:ℝ),(0:X))) =
    -(2 * P.n (P.map p)) • P.curv p := by
  have hn := (P.n_pos (P.mem p)).ne'
  rw [P.curv_eq,smul_smul,neg_mul_neg,mul_inv_cancel₀ (mul_ne_zero two_ne_zero hn),one_smul]

/-- The frame entries `k_{ij}`. -/
theorem curv_frame (p : M) : (P.columns (P.map p))ᵀ * P.curv p * P.columns (P.map p) =
    Matrix.of fun i j => C.k i j p := by
  ext i j
  rw [P.curv_eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,P.columns_conj]
  have h := P.second_eq p (P.frame i (P.map p)) (P.frame j (P.map p))
  rw [show P.pull (fun _ => ((0:ℝ),P.frame i (P.map p))) p = C.e i.succ p from
      (congrFun (P.e_succ_eq i) p).symm,
    show P.pull (fun _ => ((0:ℝ),P.frame j (P.map p))) p = C.e j.succ p from
      (congrFun (P.e_succ_eq j) p).symm] at h
  exact h.symm

/-- The matrix `k^{αβ}`. -/
def raised (p : M) : Mat₃ := Matrix.of fun α β =>
  ∑ γ, ∑ η, P.inv (P.map p) α γ * P.inv (P.map p) β η * P.curv p γ η

theorem raised_eq (p : M) : P.raised p = P.inv (P.map p) * P.curv p * P.inv (P.map p) := by
  ext α β
  have hs := P.inv_symm (P.mem p)
  simp only [raised,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [hs.apply β η]
  ring

/-- In terms of the frame, `k^{αβ} = Σ k_{ij} E_i^α E_j^β`. -/
theorem raised_frame (p : M) : P.raised p = P.columns (P.map p) *
    (Matrix.of fun i j => C.k i j p) * (P.columns (P.map p))ᵀ := by
  rw [P.raised_eq,← P.columns_inverse (P.mem p),← P.curv_frame]
  simp only [Matrix.mul_assoc]

/-- Maximality in the coordinates. -/
theorem trace_curv (p : M) : (P.inv (P.map p) * P.curv p).trace = 0 := by
  rw [← P.columns_inverse (P.mem p),Matrix.mul_assoc,Matrix.trace_mul_comm,P.curv_frame]
  exact C.trace_zero p

/-- The evolution `∂_t G^{αβ} = 2n k^{αβ}`. -/
theorem inv_time (p : M) :
    fderivWithin ℝ P.inv Ω (P.map p) ((1:ℝ),(0:X)) = (2 * P.n (P.map p)) • P.raised p := by
  have hm := P.mem p
  obtain ⟨L,hL,he⟩ := Elliptic.ScalarChart.differential_inverse (P.gram_has hm)
    (P.det_pos hm).ne'
  rw [show P.inv = fun z => (P.gram z)⁻¹ from rfl,hL.fderivWithin (P.unique _ hm),he,
    ContinuousLinearMap.comp_apply,P.gram_time,P.raised_eq]
  simp only [inv,neg_smul,smul_neg,Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.mul_smul,
    Matrix.smul_mul]

/-- The density is constant in time. -/
theorem ρ_time (p : M) : fderivWithin ℝ P.ρ Ω (P.map p) ((1:ℝ),(0:X)) = 0 := by
  have hm := P.mem p
  obtain ⟨L,hL,he⟩ := Elliptic.ScalarChart.differential_density (P.gram_has hm) (P.det_pos hm)
  have ht := P.trace_curv p
  rw [show P.ρ = fun z => √(P.gram z).det from rfl,hL.fderivWithin (P.unique _ hm),he,
    ContinuousLinearMap.comp_apply,P.gram_time,Matrix.mul_smul,Matrix.trace_smul,
    show ((P.gram (P.map p))⁻¹ * P.curv p).trace = 0 from ht,smul_zero,mul_zero]

end ProductChart
end Curvature.Connection.Temporal
