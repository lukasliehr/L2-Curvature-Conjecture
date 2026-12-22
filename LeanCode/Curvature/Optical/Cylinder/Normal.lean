import Curvature.Optical.Cylinder.Acceleration

/-!
# Derivatives of the slice normal along the cylinder

For `st:first-optical:cylinder`(b) compute the two spatial derivatives
of N against the section and against N itself. The sharp operator uses
the Gram–Schmidt axes, so it is the metric inverse on covectors.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base}

local notation "D" => domain s

set_option backward.isDefEq.respectTransparency false

/-- Spatial vectors are determined by their components along N and the section. -/
theorem spatial_ext (hz : z ∈ D) {Y Z : TangentSpace I (A.Φ z)}
    (hY : g (A.Φ z) (A.T (A.Φ z)) Y = 0) (hZ : g (A.Φ z) (A.T (A.Φ z)) Z = 0)
    (hn : g (A.Φ z) Y (N I g t u (A.Φ z)) = g (A.Φ z) Z (N I g t u (A.Φ z)))
    (hl : ∀ w, g (A.Φ z) Y (A.lift z w) = g (A.Φ z) Z (A.lift z w)) : Y = Z := by
  by_contra hne
  have hT : g (A.Φ z) (A.T (A.Φ z)) (Y-Z) = 0 := by rw [map_sub,hY,hZ,sub_zero]
  obtain ⟨v,hv⟩ := A.identify_onto hz _ hT
  have hp := A.positive_spatial (A.Φ z) (Y-Z) hT (sub_ne_zero.mpr hne)
  have h₀ : g (A.Φ z) (Y-Z) (A.identify z v) = 0 := by
    rw [identify,map_add,map_smul,map_sub,sub_apply,sub_apply,hn,hl,sub_self,sub_self,
      smul_zero,add_zero]
  rw [hv] at h₀
  exact hp.ne' h₀

/-- Raise the index of a covector on the section with the orthonormal frame. -/
def sharp (z : Base) (ℓ : X → ℝ) : X := ∑ i, ℓ (A.axes z i) • A.axes z i

theorem axes_expand (hz : z ∈ D) (w : X) : ∑ i, A.γ z w (A.axes z i) • A.axes z i = w := by
  have h : LinearIndependent ℝ (A.axes z) :=
    Fintype.linearIndependent_iff.mpr fun c hc i => by
      have he := congrArg (A.γ z (A.axes z i)) hc
      simpa only [map_sum,map_smul,A.axes_ortho hz,smul_eq_mul,mul_ite,mul_one,mul_zero,
        Fintype.sum_ite_eq,map_zero] using he
  let e := basisOfLinearIndependentOfCardEqFinrank (b := A.axes z) h
    (by rw [finrank_euclideanSpace_fin,Fintype.card_fin])
  have he (i) : e i = A.axes z i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ..) i
  have hw := e.sum_repr w
  simp only [he] at hw
  conv_rhs => rw [← hw]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • A.axes z i) ?_
  conv_lhs => rw [← hw]
  simp only [map_sum,map_smul,sum_apply,smul_apply,A.axes_ortho hz,smul_eq_mul,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem sharp_pair (hz : z ∈ D) (ℓ : X →L[ℝ] ℝ) (w : X) : A.γ z (A.sharp z ℓ) w = ℓ w := by
  conv_rhs => rw [← A.axes_expand hz w]
  simp only [sharp,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [A.γ_symm z w,mul_comm]

theorem lift_pair (z : Base) (v w : X) :
    g (A.Φ z) (A.lift z v) (A.lift z w) = A.γ z v w := rfl

theorem lift_N (hz : z ∈ D) (x : X) : g (A.Φ z) (A.lift z x) (N I g t u (A.Φ z)) = 0 :=
  (A.metric.symm _ _ _).trans (A.N_lift hz x)

/-- The two normal derivatives, before projecting to the slice. -/
theorem normal_split (hz : z ∈ D) (V : Base) :
    A.full (A.restrict (N I g t u)) z V =
      A.metric.vectorDerivative (L I g t u) (A.Φ z) (A.push z V) -
        A.metric.vectorDerivative A.T (A.Φ z) (A.push z V) := by
  have h := A.full_add hz (A.restrict_diff A.T_smooth hz) (A.restrict_diff A.N_smooth hz) V
  rw [A.full_restrict A.T_smooth hz] at h
  have hl := A.full_restrict A.L_smooth hz V
  exact eq_sub_of_add_eq' (h.symm.trans hl)

theorem normal_unit_deriv (hz : z ∈ D) (V : Base) :
    g (A.Φ z) (A.full (A.restrict (N I g t u)) z V) (N I g t u (A.Φ z)) = 0 := by
  have h := A.pairing hz (A.restrict_diff A.N_smooth hz) (A.restrict_diff A.N_smooth hz) V
  have he : (fun y => g (A.Φ y) (A.restrict (N I g t u) y) (A.restrict (N I g t u) y)) =
      fun _ => (1:ℝ) := funext fun y => A.N_unit (A.Φ y)
  rw [he,fderivWithin_const_apply,zero_apply,
    A.metric.symm (A.Φ z) (A.restrict (N I g t u) z)] at h
  exact (by linarith : _ = (0:ℝ))

theorem normal_screen (hz : z ∈ D) (x w : X) :
    g (A.Φ z) (A.full (A.restrict (N I g t u)) z (0,x)) (A.lift z w) = A.θ z x w := by
  rw [A.normal_split hz,map_sub,sub_apply,sub_eq_add_neg]
  rfl

theorem normal_generator (hz : z ∈ D) (w : X) :
    g (A.Φ z) (A.full (A.restrict (N I g t u)) z (A.generator z)) (A.lift z w) =
      A.κBar z w := by
  have hw : mvfderiv I t (A.Φ z) (A.lift z w) = 0 := A.push_time hz (0,w)
  have ha := normal_acceleration A.metric A.atlas A.clock A.timelike (A.Φ z) hw
  rw [A.normal_split hz,A.push_generator hz,map_sub,sub_apply,A.L_acceleration hz,zero_sub,
    L,map_add,map_add,add_apply,ha,κBar,κ,k,SmoothMetric.secondForm,v]
  ring

end Curvature.Optical.Cylinder.Data
