import Curvature.Initial.ForcedStrip.Angular.Round

/-!
# Flat values and incoming traces

Lemma 49.11 (`st:initial-angular:normalization-lemma`). Openness of
the affine collar allows differentiation at fixed spatial points.
At the incoming plane only continuity on the closed strip is used.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)

open Parabolic.Graph (form_one Plane)
open Continuity (times box)

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient}

theorem open_collar (w : Sphere) : IsOpen (collar w) :=
  isOpen_Ioo.preimage (continuous_id.inner continuous_const)

theorem collar_exterior (hx : x ∈ collar w) : 1 < ‖x‖ := by
  have hh := abs_real_inner_le_norm x w.val
  rw [norm_eq_of_mem_sphere,mul_one] at hh
  linarith [(abs_le.mp hh).1,hx.2]

theorem collar_arc (d : Direction w) (hx : x ∈ collar w) :
    ∀ᶠ t in 𝓝 (0:ℝ), x ∈ collar (d.arc t) := by
  have hh : ⟪x,(d.arc 0).val⟫ ∈ Ioo (-2:ℝ) (-1) := by rw [d.arc_zero]; exact hx
  exact (continuous_const.inner d.arc_smooth.continuous).continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds hh)

theorem regular_incoming {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ambient → E} (hu : Regular (F.S w) u) (he : ∀ y ∈ collar w, u y = 0)
    (hx : x ∈ F.P w (-2)) : u x = 0 := by
  let L : ℝ → Ambient := fun s => F.X w (s,F.foot w x)
  have hc : ContinuousOn L (times (-1)) :=
    (F.smooth_X w).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨Icc_subset_Icc_right (by norm_num : (-1:ℝ) ≤ 2) hs,trivial⟩
  have hh : ContinuousOn (u ∘ L) (times (-1)) := hu.smooth.continuousOn.comp hc
    fun s hs => F.mem w ⟨Icc_subset_Icc_right (by norm_num : (-1:ℝ) ≤ 2) hs,trivial⟩
  have hi : EqOn (u ∘ L) (fun _ => 0) (Ioo (-2:ℝ) (-1)) := by
    intro s hs
    apply he
    change ⟪F.X w (s,F.foot w x),w.val⟫ ∈ Ioo (-2:ℝ) (-1)
    rw [F.height_X,F.flat _ _ (Ioo_subset_Icc_self hs)]
    exact hs
  have h₀ : (-2:ℝ) ∈ times (-1) := ⟨le_rfl,by norm_num⟩
  have hv := hi.of_subset_closure hh continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-2:ℝ) ≠ -1)]) h₀
  have hl : L (-2) = x := by
    have hl := F.X_labels w hx.1
    rw [Phase.labels,hx.2] at hl
    exact hl
  exact (congrArg u hl.symm).trans hv

namespace Datum

variable (H : Datum T CL ε g k F)
include H

theorem collar_metric (hx : x ∈ collar w) : g x = 1 :=
  (H.ambient.exterior x (collar_exterior hx).le).1

theorem collar_connection (hx : x ∈ collar w) (X Y : Ambient) :
    Chart.christoffel (field g) x X Y = 0 := by
  have he : field g =ᶠ[𝓝 x] (fun _ => form 1) := by
    filter_upwards [(open_collar w).mem_nhds hx] with y hy using congrArg form (H.collar_metric hy)
  have hz : Chart.koszul (fderiv ℝ (field g) x) X Y = 0 := by
    rw [he.fderiv_eq]
    ext Z
    simp [Chart.koszul_apply]
  rw [Chart.christoffel_apply,hz,map_zero]

theorem collar_base (hx : x ∈ collar w) : F.a g w x = 1 ∧ F.N g w x = w.val := by
  have hm := (open_collar w).mem_nhds hx
  have hs : F.S w ∈ 𝓝 x := mem_of_superset hm fun _ hy => (F.collar_inverse w hy).1.1
  have he : (fun y => F.u (y,w)) =ᶠ[𝓝 x] form (g x) w.val := by
    filter_upwards [hm] with y hy
    rw [H.collar_metric hx,form_one,real_inner_comm]
    exact (F.collar_inverse w hy).2
  have hd : F.du w x = form (g x) w.val := by
    rw [Phase.du,fderivWithin_of_mem_nhds hs,he.fderiv_eq]
    exact (form (g x) w.val).hasFDerivAt.fderiv
  have hg : F.gradient g w x = w.val := by
    rw [Phase.gradient,hd]
    exact (RicciCoordinates.form_invertible (H.ambient.data.positive x).det_pos.ne').inverse_apply_self _
  have ha : F.a g w x = 1 := by
    rw [Phase.a,hg,H.collar_metric hx,form_one]
    simp
  exact ⟨ha,by rw [Phase.N,ha,hg,one_smul]⟩

theorem collar_theta (hx : x ∈ collar w) (X Y : Ambient) : F.theta g w x X Y = 0 := by
  have hm := (open_collar w).mem_nhds hx
  have he : F.N g w =ᶠ[𝓝 x] fun _ => w.val := by
    filter_upwards [hm] with y hy using (H.collar_base hy).2
  have hs : F.S w ∈ 𝓝 x := mem_of_superset hm fun _ hy => (F.collar_inverse w hy).1.1
  simp [Phase.theta,Phase.vectorDP,Phase.vectorD,H.collar_connection hx,
    fderivWithin_of_mem_nhds hs,he.fderiv_eq]

theorem collar_lapse (d : Direction w) (hx : x ∈ collar w) :
    F.v w g d x = 0 ∧ F.secondLapse w g d x = 0 := by
  refine ((H.inverse.joint_a H.ambient).jet d H.inverse (F.collar_inverse w hx).1).eq
    (Jet.const 1) ?_
  filter_upwards [collar_arc d hx] with t ht using (H.collar_base ht).1

theorem collar_r (d : Direction w) (hx : x ∈ collar w) : F.r w g d x = 0 := by
  have hm := (open_collar w).mem_nhds hx
  have he : F.v w g d =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hm] with y hy using (H.collar_lapse d hy).1
  have hs : F.S w ∈ 𝓝 x := mem_of_superset hm fun _ hy => (F.collar_inverse w hy).1.1
  rw [Phase.r,F.nScalar_eq H.ambient.data.positive,fderivWithin_of_mem_nhds hs,he.fderiv_eq]
  simp

theorem collar_normal (d : Direction w) (hx : x ∈ collar w) :
    F.W w g d x = d.e ∧ F.Z w g d x = -w.val := by
  refine ((H.inverse.joint_N H.ambient).jet d H.inverse (F.collar_inverse w hx).1).eq
    d.arc_jet ?_
  filter_upwards [collar_arc d hx] with t ht using (H.collar_base ht).2

theorem collar_arrays (d : Direction w) (hx : x ∈ collar w) :
    F.T₁ w g d x = 0 ∧ F.T₂ w g d x = 0 := by
  refine ((H.inverse.joint_thetaArray H.ambient).jet d H.inverse
    (F.collar_inverse w hx).1).eq (Jet.const 0) ?_
  filter_upwards [collar_arc d hx] with t ht
  exact PiLp.ext fun _ => H.collar_theta ht _ _

theorem incoming_zero (d : Direction w) (hx : x ∈ F.P w (-2)) :
    F.v w g d x = 0 ∧ F.secondLapse w g d x = 0 ∧ F.r w g d x = 0 ∧
    F.T₁ w g d x = 0 ∧ F.T₂ w g d x = 0 := by
  obtain ⟨hv,hr,hw,_,_,ht,hu⟩ := H.variations d
  exact ⟨regular_incoming hv (fun _ hy => (H.collar_lapse d hy).1) hx,
    regular_incoming hw (fun _ hy => (H.collar_lapse d hy).2) hx,
    regular_incoming hr (fun _ hy => H.collar_r d hy) hx,
    regular_incoming ht (fun _ hy => (H.collar_arrays d hy).1) hx,
    regular_incoming hu (fun _ hy => (H.collar_arrays d hy).2) hx⟩

end Datum
end Curvature.Initial.ForcedStrip
