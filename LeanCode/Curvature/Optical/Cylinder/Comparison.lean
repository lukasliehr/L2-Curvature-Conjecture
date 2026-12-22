import Curvature.Optical.Cylinder.Screen

/-!
# Cylinder geometry and connection comparison

Lemma 75.20 (`st:first-optical:cylinder`). The cylinder has unit
generator and divergence τ. The connections agree on the screen part,
and their normal parts are given by χ and θ. The difference Q under
the isometry only involves the second form k. Every identity holds at
both time caps, since the derivatives are taken within the slab.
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
local notation "ν" => N I g t u

set_option backward.isDefEq.respectTransparency false

/-! ## Covectors on the section -/

theorem sharp_χ (hz : z ∈ D) (x w : X) : A.γ z (A.sharp z (A.χ z x)) w = A.χ z x w :=
  A.sharp_pair hz ((g (A.Φ z) (A.metric.vectorDerivative (L I g t u) (A.Φ z)
    (A.lift z x))).comp (A.lift z)) w

theorem sharp_kP (hz : z ∈ D) (x w : X) : A.γ z (A.sharp z (A.kP z x)) w = A.kP z x w :=
  A.sharp_pair hz (-(g (A.Φ z) (A.metric.vectorDerivative A.T (A.Φ z)
    (A.lift z x))).comp (A.lift z)) w

theorem sharp_θ (hz : z ∈ D) (x w : X) : A.γ z (A.sharp z (A.θ z x)) w = A.θ z x w :=
  A.sharp_pair hz ((g (A.Φ z) (A.metric.vectorDerivative (L I g t u) (A.Φ z)
    (A.lift z x))).comp (A.lift z) + -(g (A.Φ z) (A.metric.vectorDerivative A.T (A.Φ z)
    (A.lift z x))).comp (A.lift z)) w

theorem sharp_κ (hz : z ∈ D) (w : X) : A.γ z (A.sharp z (A.κ z)) w = A.κ z w :=
  A.sharp_pair hz (-(g (A.Φ z) (A.metric.vectorDerivative A.T (A.Φ z)
    (ν (A.Φ z)))).comp (A.lift z)) w

theorem sharp_v (hz : z ∈ D) (w : X) : A.γ z (A.sharp z (A.v z)) w = A.v z w :=
  A.sharp_pair hz ((mvfderiv I (Real.log ∘ lapse I g t) (A.Φ z)).comp (A.lift z)) w

theorem sharp_κBar (hz : z ∈ D) (w : X) : A.γ z (A.sharp z (A.κBar z)) w = A.κBar z w :=
  A.sharp_pair hz (-(g (A.Φ z) (A.metric.vectorDerivative A.T (A.Φ z)
    (ν (A.Φ z)))).comp (A.lift z) -
      (mvfderiv I (Real.log ∘ lapse I g t) (A.Φ z)).comp (A.lift z)) w

/-! ## The metric and the divergence of the generator -/

theorem generator_unit (hz : z ∈ D) : A.h z (A.generator z) (A.generator z) = 1 :=
  A.frame_ortho hz 0 0

theorem generator_divergence (hz : z ∈ D) :
    ∑ i, A.h z (A.nabla A.generator z (A.frame z i)) (A.frame z i) = A.τ z := by
  have hχ : A.χ z 0 0 = 0 := by simp [χ]
  have hv : A.v z 0 = 0 := by simp [v]
  rw [Fin.sum_univ_succ,A.generator_pair hz]
  simp only [frame,Fin.cons_zero,Fin.cons_succ,A.generator_pair hz,τ,
    show (A.generator z).2 = 0 from rfl,hχ,hv,mul_zero,zero_mul,sub_zero,zero_add]

/-! ## The five connection formulas -/

theorem generator_screen (hz : z ∈ D) (x : X) :
    A.nabla A.generator z (0,x) = (0,A.sharp z (A.χ z x)) :=
  A.h_ext hz fun W => by
    rw [A.generator_pair hz,A.h_apply,A.sharp_χ hz]
    ring

theorem generator_acceleration (hz : z ∈ D) :
    A.nabla A.generator z (A.generator z) = (0,-A.sharp z (A.v z)) :=
  A.h_ext hz fun W => by
    have hχ (w : X) : A.χ z 0 w = 0 := by simp [χ]
    rw [A.generator_pair hz,A.h_apply,map_neg (A.γ z),neg_apply,A.sharp_v hz,
      show (A.generator z).1 = (A.n z)⁻¹ from rfl,show (A.generator z).2 = 0 from rfl,hχ,
      inv_mul_cancel₀ (A.n_pos z).ne']
    ring

/-- The cylinder connection on section vectors has the same screen part as the
ambient one. Its normal part is the second fundamental form in every direction. -/
theorem section_formula (hz : z ∈ D) {Y : Base → X} (hY : DifferentiableWithinAt ℝ Y D z)
    (V : Base) :
    A.identify z (A.nabla (fun y => (0,Y y)) z V) =
      A.nablaP (fun y => A.lift y (Y y)) z V +
        (V.1 * A.n z * A.v z (Y z) - A.χ z V.2 (Y z)) • ν (A.Φ z) := by
  have hn := (A.n_pos z).ne'
  have hd : fderivWithin ℝ (fun y => ((0:ℝ),Y y)) D z V = (0,fderivWithin ℝ Y D z V) :=
    DFunLike.congr_fun (((hasFDerivWithinAt_const (0:ℝ) z D).prodMk
      hY.hasFDerivWithinAt).fderivWithin (A.unique hz)) V
  have hp := A.nablaP_plane (fun y => A.lift y (Y y)) z V
  have hT : g (A.Φ z) (A.T (A.Φ z)) (A.nablaP (fun y => A.lift y (Y y)) z V) = 0 := hp.1
  have hN : g (A.Φ z) (A.nablaP (fun y => A.lift y (Y y)) z V) (ν (A.Φ z)) = 0 :=
    (A.metric.symm _ _ _).trans hp.2
  apply A.spatial_ext hz (A.identify_spatial hz _)
  · rw [map_add,map_smul,hT,A.N_spatial,smul_zero,add_zero]
  · rw [map_add,add_apply,map_smul,smul_apply,hN,A.N_unit,zero_add,smul_eq_mul,mul_one,
      ← A.identify_generator z,A.identify_isometry hz,nabla,hd,map_add,add_apply]
    have h := A.Γ_pair hz V (0,Y z) (A.generator z)
    have hg : A.generator z = (A.n z)⁻¹ • ((1,0) : Base) := by simp [generator,Prod.smul_mk]
    have ht : fderivWithin ℝ A.γ D z (A.generator z) V.2 (Y z) = 2 * A.χ z V.2 (Y z) := by
      rw [hg,map_smul,smul_apply,smul_apply,A.γ_time hz,smul_eq_mul]
      field_simp
    rw [A.dh_apply hz,A.dh_apply hz,A.dh_apply hz,ht,A.dn_screen hz] at h
    simp only [show (A.generator z).1 = (A.n z)⁻¹ from rfl,
      show (A.generator z).2 = 0 from rfl,map_zero,add_zero,mul_zero,zero_mul,zero_add] at h
    rw [A.h_apply]
    simp only [show (A.generator z).2 = 0 from rfl,map_zero,mul_zero,zero_mul,zero_add]
    field_simp at h ⊢
    linear_combination h
  · intro w
    have hw : g (A.Φ z) (A.nablaP (fun y => A.lift y (Y y)) z V) (A.lift z w) =
        g (A.Φ z) (A.full (fun y => A.lift y (Y y)) z V) (A.lift z w) :=
      (A.screen (A.Φ z)).proj_pair _ ⟨A.lift z w,A.lift_screen hz w⟩
    have hk := A.koszul hz V (0,Y z) (0,w)
    have h := A.Γ_pair hz V (0,Y z) (0,w)
    rw [A.dh_apply hz,A.dh_apply hz,A.dh_apply hz] at h
    rw [map_add,add_apply,map_smul,smul_apply,A.N_lift hz,smul_zero,add_zero,hw,
      A.lift_eval hz hY,map_add,add_apply,A.lift_pair,← A.identify_screen z w,
      A.identify_isometry hz,nabla,hd,map_add,add_apply,A.h_apply]
    rw [show A.push z (0,w) = A.identify z (0,w) from (A.identify_screen z w).symm] at hk
    simp only [mul_zero,zero_add] at h ⊢
    linear_combination (1/2:ℝ) * h - (1/2:ℝ) * hk

theorem section_generator (hz : z ∈ D) {Y : Base → X} (hY : DifferentiableWithinAt ℝ Y D z) :
    A.identify z (A.nabla (fun y => (0,Y y)) z (A.generator z)) =
      A.nablaP (fun y => A.lift y (Y y)) z (A.generator z) + A.v z (Y z) • ν (A.Φ z) := by
  have hχ : A.χ z 0 (Y z) = 0 := by simp [χ]
  rw [A.section_formula hz hY,show (A.generator z).1 = (A.n z)⁻¹ from rfl,
    show (A.generator z).2 = 0 from rfl,hχ,inv_mul_cancel₀ (A.n_pos z).ne',one_mul,sub_zero]

/-- The same formula for the pushed vectors, where the generator is L. -/
theorem push_section_generator (hz : z ∈ D) {Y : Base → X}
    (hY : DifferentiableWithinAt ℝ Y D z) :
    A.push z (A.nabla (fun y => (0,Y y)) z (A.generator z)) =
      A.nablaP (fun y => A.lift y (Y y)) z (A.generator z) + A.v z (Y z) • L I g t u (A.Φ z) := by
  have h := A.section_generator hz hY
  have hp := A.nablaP_plane (fun y => A.lift y (Y y)) z (A.generator z)
  have hN : g (A.Φ z) (A.nablaP (fun y => A.lift y (Y y)) z (A.generator z)) (ν (A.Φ z)) = 0 :=
    (A.metric.symm _ _ _).trans hp.2
  have hn : A.n z * (A.nabla (fun y => (0,Y y)) z (A.generator z)).1 = A.v z (Y z) := by
    have he := congrArg (fun T => g (A.Φ z) T (ν (A.Φ z))) h
    simp only [identify,map_add,add_apply,map_smul,smul_apply,hN,A.N_unit,A.lift_N hz,
      smul_eq_mul,mul_one,add_zero,zero_add] at he
    exact he
  rw [A.push_eq hz,h,hn,L,smul_add]
  abel

theorem normal_screen_eq (hz : z ∈ D) (x : X) :
    A.nablaE (A.restrict ν) z (0,x) = A.lift z (A.sharp z (A.θ z x)) := by
  apply A.spatial_ext hz (A.nablaE_spatial _ _ _) (A.T_lift hz _)
  · rw [A.nablaE_pairing hz _ _ (A.N_spatial _),A.normal_unit_deriv hz,A.lift_N hz]
  · intro w
    rw [A.nablaE_pairing hz _ _ (A.T_lift hz _),A.normal_screen hz,A.lift_pair,A.sharp_θ hz]

theorem normal_generator_eq (hz : z ∈ D) :
    A.nablaE (A.restrict ν) z (A.generator z) = A.lift z (A.sharp z (A.κBar z)) := by
  apply A.spatial_ext hz (A.nablaE_spatial _ _ _) (A.T_lift hz _)
  · rw [A.nablaE_pairing hz _ _ (A.N_spatial _),A.normal_unit_deriv hz,A.lift_N hz]
  · intro w
    rw [A.nablaE_pairing hz _ _ (A.T_lift hz _),A.normal_generator hz,A.lift_pair,A.sharp_κBar hz]

/-! ## The difference of the connections -/

theorem Q_generator (hz : z ∈ D) (V : Base) :
    A.Q z V (A.generator z) =
      A.nablaE (A.restrict ν) z V - A.identify z (A.nabla A.generator z V) := by
  have hy : DifferentiableWithinAt ℝ A.generator D z :=
    ((A.n_diff hz).inv (A.n_pos z).ne').prodMk (differentiableWithinAt_const _)
  have h := A.D_eval hz A.identifyL_spatial (A.identify_components_diff hz) hy V
  have he : (fun y => A.identifyL y (A.generator y)) = A.restrict ν :=
    funext fun y => A.identify_generator y
  rw [he] at h
  exact h

theorem Q_screen_generator (hz : z ∈ D) (x : X) :
    A.Q z (0,x) (A.generator z) = A.lift z (A.sharp z (A.kP z x)) := by
  rw [A.Q_generator hz,A.normal_screen_eq hz,A.generator_screen hz,A.identify_screen,← map_sub]
  apply congrArg (A.lift z)
  rw [sharp,sharp,sharp,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul,θ,add_sub_cancel_left]

theorem Q_generator_generator (hz : z ∈ D) :
    A.Q z (A.generator z) (A.generator z) = A.lift z (A.sharp z (A.κ z)) := by
  rw [A.Q_generator hz,A.normal_generator_eq hz,A.generator_acceleration hz,A.identify_screen,
    map_neg,sub_neg_eq_add,← map_add]
  apply congrArg (A.lift z)
  rw [sharp,sharp,sharp,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul,κBar,sub_add_cancel]

/-- On a screen input only the N component of the difference survives. -/
theorem Q_screen (hz : z ∈ D) (V : Base) (w : X) :
    A.Q z V (0,w) = -(g (A.Φ z) (A.full (A.restrict ν) z V) (A.lift z w) +
      V.1 * A.n z * A.v z w - A.χ z V.2 w) • ν (A.Φ z) := by
  have hf := A.section_formula hz (Y := fun _ => w) (differentiableWithinAt_const _) V
  have hc : A.nabla (fun _ => ((0:ℝ),w)) z V = A.Γ z V (0,w) := by
    rw [nabla,fderivWithin_const_apply,zero_apply,zero_add]
  have hs : (fun y => A.identify y (0,w)) = A.pushed (0,w) :=
    funext fun y => A.identify_screen y w
  have hn : g (A.Φ z) (A.full (A.pushed (0,w)) z V) (ν (A.Φ z)) =
      -g (A.Φ z) (A.full (A.restrict ν) z V) (A.lift z w) := by
    have h := A.pairing hz (A.pushed_diff hz (0,w)) (A.restrict_diff A.N_smooth hz) V
    have he : ∀ y ∈ D, g (A.Φ y) (A.pushed (0,w) y) (A.restrict ν y) = (fun _ => (0:ℝ)) y :=
      fun y hy => A.lift_N hy w
    rw [fderivWithin_congr he (he z hz),fderivWithin_const_apply,zero_apply,
      A.metric.symm (A.Φ z) (A.pushed (0,w) z)] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  rw [hc] at hf
  rw [Q,hf,hs,A.nablaE_split hz,hn]
  change A.nablaP (A.pushed (0,w)) z V + _ - (A.nablaP (A.pushed (0,w)) z V + _) = _
  rw [add_sub_add_left_eq_sub,← sub_smul]
  congr 1
  ring

theorem Q_screen_screen (hz : z ∈ D) (x w : X) :
    A.Q z (0,x) (0,w) = -A.kP z x w • ν (A.Φ z) := by
  rw [A.Q_screen hz,A.normal_screen hz,θ]
  congr 1
  ring

theorem Q_generator_screen (hz : z ∈ D) (w : X) :
    A.Q z (A.generator z) (0,w) = -A.κ z w • ν (A.Φ z) := by
  have hχ : A.χ z 0 w = 0 := by simp [χ]
  rw [A.Q_screen hz,A.normal_generator hz,κBar,show (A.generator z).1 = (A.n z)⁻¹ from rfl,
    show (A.generator z).2 = 0 from rfl,hχ,inv_mul_cancel₀ (A.n_pos z).ne']
  congr 1
  ring

end Curvature.Optical.Cylinder.Data
