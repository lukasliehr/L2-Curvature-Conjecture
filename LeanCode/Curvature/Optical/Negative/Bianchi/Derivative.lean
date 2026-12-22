import Curvature.Optical.Negative.Bianchi.Spatial
import Curvature.Optical.Negative.Bianchi.Divergence

/-!
# Differentiating the three signed curvature components

For `st:mainresultpres:retained-null:bianchi` use the identities
of the positive frame throughout its neighbourhood. This fixes the
sign of the dual scalar and gives constant entries of the area form
when differentiating the spatial curvature sum.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open NormalFoliation
open Tensor (oneFormEquiv)
open Bel.Null (Index J)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {o : f.Oriented} {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "Field" => TangentField (ℝ × E) (I × M)
local notation "R" => 𝓘(ℝ,ℝ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace Bianchi

theorem smooth_entry (a : Data (E := E) I M) {U : Set (I × M)} (ho : IsOpen U)
    {X Y Z W : Field} (hX : SmoothOn X U) (hY : SmoothOn Y U)
    (hZ : SmoothOn Z U) (hW : SmoothOn W U) :
    ContMDiffOn A R ∞ (entry a.smooth X Y Z W) U := by
  let V : Fin 4 → Field := ![X,Y,Z,W]
  have hV (i) : SmoothOn (V i) U := by
    fin_cases i
    · exact hX
    · exact hY
    · exact hZ
    · exact hW
  refine (smooth_value ho (regular_mono (a.smooth.smooth_curvatureTensor (finBasis ℝ _))
    (subset_univ U)) hV).congr ?_
  intro q _
  rw [value,a.smooth.curvatureTensor_apply]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem act_multiple {U : Set (I × M)} (ho : IsOpen U) (hp : p ∈ U)
    {u v : I × M → ℝ} (hv : ContMDiffOn A R ∞ v U)
    (X : Field) (c : ℝ) (he : ∀ q ∈ U, u q = c * v q) :
    act X u p = c * act X v p := by
  have hh : u =ᶠ[𝓝 p] fun q => c * v q := (ho.eventually_mem hp).mono he
  refine (DFunLike.congr_fun (hh.mfderiv_eq (I := A) (I' := R)) (X p)).trans ?_
  change mvfderiv A (fun q => c * v q) p _ = _
  rw [mvfderiv_fun_mul mdifferentiableAt_const
    ((hv.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)),
    mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul]
  rfl

end Bianchi

namespace Negative
open Bianchi

theorem smooth_rho (f : Negative a O) : ContMDiffOn A R ∞ f.rho O := by
  have h := smooth_entry a f.isOpen f.phase.smooth_Lbar f.phase.smooth_L
    f.phase.smooth_Lbar f.phase.smooth_L
  exact h.div₀ contMDiffOn_const (fun _ _ => by norm_num)

theorem smooth_sigmaField (f : Negative a O) (o : f.Oriented) :
    ContMDiffOn A R ∞ (f.sigmaField o) O := by
  intro p hp
  obtain ⟨F⟩ := Frame.exists_frame f o hp
  have hk := smooth_entry a F.ho (F.frame.vector 0).1 (F.frame.vector 1).1
    (f.phase.smooth_Lbar.mono F.hw) (f.phase.smooth_L.mono F.hw)
  have he : f.sigmaField o =ᶠ[𝓝 p] fun q =>
      entry a.smooth (F.e 0) (F.e 1) f.B f.L q / 2 := by
    filter_upwards [F.ho.eventually_mem F.mem] with q hq
    rw [entry, F.dual hq, show J 0 1 = 1 from rfl, mul_one]
    ring
  exact (((hk.contMDiffAt (F.ho.mem_nhds F.mem)).div₀ contMDiffAt_const
    (by norm_num : (2 : ℝ) ≠ 0)).congr_of_eventuallyEq he).contMDiffWithinAt

end Negative

namespace Bianchi.Frame
variable (F : Frame f o p)

theorem Q_L (b : Basis ι ℝ (ℝ × E)) (i : Index) :
    a.smooth.jet 1 p ![f.L p,f.B p,F.e i p,f.B p,f.L p] =
      -2 * F.comp (f.screen.derivative b f.L f.betaBar) i -
        slots a.smooth f.L f.B (F.e i) f.B f.L p := by
  let u := fun q => oneFormEquiv _ (f.betaBar q) (F.e i q)
  have hu : ContMDiffOn A R ∞ u F.W := by
    refine (smooth_value (X := fun _ => F.e i) F.ho (regular_mono (f.isForm_betaBar b).1 F.hw)
      (fun _ => (F.frame.vector i).1)).congr ?_
    intro q _
    letI := tangent_finite A q
    exact (value_one (f.betaBar q) (fun _ => F.e i q)).symm
  have he : act f.L (entry a.smooth f.B (F.e i) f.B f.L) p = -2 * act f.L u p := by
    refine act_multiple F.ho F.mem hu _ _ ?_
    intro q hq
    rw [entry,a.smooth.four_swap_first,F.betaBar hq,neg_mul]
  have hd : F.comp (f.screen.derivative b f.L f.betaBar) i = act f.L u p := by
    rw [comp,f.screen.derivative_one F.mem (f.isForm_betaBar b) (F.frame.vector i),
      F.normal,map_zero,sub_zero]
  rw [product_rule a.smooth F.ho F.mem f.L (f.phase.smooth_Lbar.mono F.hw)
    (F.frame.vector i).1 (f.phase.smooth_Lbar.mono F.hw) (f.phase.smooth_L.mono F.hw), he, hd]

theorem Q_A (i : Index) :
    a.smooth.jet 1 p ![F.e i p,f.L p,f.B p,f.B p,f.L p] =
      -4 * F.comp (f.screen.dP f.rho) i - slots a.smooth (F.e i) f.L f.B f.B f.L p := by
  have he : act (F.e i) (entry a.smooth f.L f.B f.B f.L) p = -4 * act (F.e i) f.rho p :=
    act_multiple f.isOpen F.hp f.smooth_rho _ _ (fun _ _ => L_B_B_L f _)
  rw [product_rule a.smooth f.isOpen F.hp (F.e i) f.phase.smooth_L
    f.phase.smooth_Lbar f.phase.smooth_Lbar f.phase.smooth_L, he, comp,
    f.screen.dP_on _ ⟨_,(F.frame.vector i).2 p F.mem⟩]
  rfl

theorem Q_c (c i : Index) :
    a.smooth.jet 1 p ![F.e c p,F.e c p,F.e i p,f.B p,f.L p] =
      -2 * (J i c * F.comp (f.screen.dP (f.sigmaField o)) c) -
        slots a.smooth (F.e c) (F.e c) (F.e i) f.B f.L p := by
  have he : act (F.e c) (entry a.smooth (F.e c) (F.e i) f.B f.L) p =
      (2 * J c i) * act (F.e c) (f.sigmaField o) p :=
    act_multiple F.ho F.mem ((f.smooth_sigmaField o).mono F.hw) _ _
      (fun _ hq => F.dual hq c i)
  rw [product_rule a.smooth F.ho F.mem (F.e c) (F.frame.vector c).1 (F.frame.vector i).1
    (f.phase.smooth_Lbar.mono F.hw) (f.phase.smooth_L.mono F.hw), he, J_skew i c,
    comp, f.screen.dP_on _ ⟨_,(F.frame.vector c).2 p F.mem⟩, act]
  ring

theorem transport (b : Basis ι ℝ (ℝ × E)) (i : Index) :
    F.comp (f.screen.derivative b f.L f.betaBar) i = -F.comp (f.screen.dP f.rho) i +
      F.comp (f.star o (f.screen.dP (f.sigmaField o))) i + F.comp (f.bianchiError o) i := by
  have h := divergence f F.hp (F.ortho F.mem) (F.e i p)
  simp only [F.basis_val, F.Q_c, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [F.Q_L b, F.Q_A, ← F.star] at h
  rw [← F.slot_combination i]
  linarith only [h]

end Bianchi.Frame
end Curvature.Optical
