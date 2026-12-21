import Curvature.Registration.SmallGraph.Charts

/-!
# Height and slope bounds on the fixed spatial ball

For `st:fe001-1:graphs` differentiate on the spatial ball at fixed
clock. The time derivative of the lift at a cap is not required for
the slope estimate. The metric increment is estimated along the
vertical segment in the reference cylinder.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P]

variable {h : Physical I g J t F 0 T γ} {c : J} {R : Reference P}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}

namespace SmallGraph

open Sobolev (axis)

variable {d : Setting h c R} {f : Registered d} {a B A ε b : ℝ} {pstar : X → M}
    {ψ : Model → M} {η : Model → ℝ}

open Metric

variable {φ : Model → M} {κ : Model → ℝ} (ctrl : Control f a ε A B pstar)
    (br : Branch I g t f.Y R.G R.ν d.U₁ (margin f a) pstar 0 T ψ η)
    (ext : Crossing.Conclusion f 4 5 0 4 4 ψ η φ κ)

open Einstein (point spacePart)

def cylinder (a r : ℝ) := {y : Target | |y 0| < a ∧ ‖spacePart y‖ < r}

include ctrl in
theorem metric_increment (hv : R.V = cylinder a 6) {y : Target} (hy : y ∈ R.V) :
    ‖R.G y - R.G (point 0 (spacePart y))‖ ≤ B * |y 0| := by
  let z := fun s => point s (spacePart y)
  let U := uIcc (0:ℝ) (y 0)
  have hz : MapsTo z U R.V := by
    rw [hv] at hy ⊢
    intro s hs
    have hh : |s| < a := by
      have hh := abs_lt.mp hy.1
      change s ∈ Icc (min 0 (y 0)) (max 0 (y 0)) at hs
      exact abs_lt.mpr ⟨(lt_min (neg_neg_of_pos ctrl.height) hh.1).trans_le hs.1,
        hs.2.trans_lt (max_lt ctrl.height hh.2)⟩
    exact ⟨hh,by rw [show z s = _ from rfl,Einstein.spacePart_point]; exact hy.2⟩
  have hd (s) (hs : s ∈ U) :
      HasDerivWithinAt (R.G ∘ z) (fderiv ℝ R.G (z s) (axis 0)) U s := by
    have hc : HasDerivAt z (axis 0) s := by
      rw [← Einstein.spacetime_time]
      exact Einstein.spacetime.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (spacePart y)))
    exact (((R.G_smooth.contDiffAt (R.V_open.mem_nhds (hz hs))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s hc).hasDerivWithinAt
  have hh (s) (hs : s ∈ U) : ‖fderiv ℝ R.G (z s) (axis 0)‖ ≤ B := by
    simpa using (fderiv ℝ R.G (z s)).le_of_opNorm_le
      ((operator_le_entries _).trans (ctrl.entries _ (hz hs))) (axis 0)
  have H := (convex_uIcc (0:ℝ) (y 0)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hh
    left_mem_uIcc right_mem_uIcc
  simpa only [Function.comp_apply,z,Einstein.point_spacePart,sub_zero,Real.norm_eq_abs] using H

include ctrl ext

theorem height_partial {s : ℝ} (hs : s ∈ Icc 0 T) {x : X} (hx : x ∈ ball (0:X) 3)
    (i : Fin 3) :
    let p := φ (s,x)
    let w := pushedNormal I g t f.Y p
    fderiv ℝ (fun y => κ (s,y)) x (axis i) =
      R.G (f.Y p) w (axis i.succ) / (-R.G (f.Y p) w (axis 0)) := by
  intro p w
  let m := fun y => φ (s,y)
  let k := fun y => κ (s,y)
  have hm := (slice_smooth ctrl ext hs).contMDiffAt (isOpen_ball.mem_nhds hx)
  have hk := (height_smooth ctrl ext hs).contDiffAt (isOpen_ball.mem_nhds hx)
  have he (y) (hy : y ∈ ball (0:X) 3) :=
    strip_subset ctrl (show (s,y) ∈ strip T from ⟨hs,hy⟩)
  have h₁ : t ∘ m =ᶠ[𝓝 x] fun _ => s :=
    (isOpen_ball.eventually_mem hx).mono fun y hy => ext.on_ball.time _ (he y hy)
  have h₂ : f.Y ∘ m =ᶠ[𝓝 x] Einstein.spacetime ∘ fun y => (k y,y) :=
    (isOpen_ball.eventually_mem hx).mono fun y hy => ext.on_ball.value _ (he y hy)
  let v := mfderiv S I m x (axis i)
  have ht : mvfderiv I t p v = 0 := by
    have hh := mfderiv_comp_apply x ((clock_smooth d.smooth.1.clock).mdifferentiable (by simp) _)
      (hm.mdifferentiableAt (by simp)) (axis i)
    rw [h₁.mfderiv_eq (I := S) (I' := 𝓘(ℝ,ℝ)),mfderiv_eq_fderiv,fderiv_fun_const] at hh
    exact hh.symm
  have hv : mvfderiv I f.Y p v = fderiv ℝ k x (axis i) • axis 0 + axis i.succ := by
    have hh := mfderiv_comp_apply x (f.solution.smooth.mdifferentiable (by simp) _)
      (hm.mdifferentiableAt (by simp)) (axis i)
    have hd := (hk.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hasFDerivAt_id (𝕜 := ℝ) x)
    rw [h₂.mfderiv_eq (I := S) (I' := D₄),mfderiv_eq_fderiv] at hh
    have he := DFunLike.congr_fun (Einstein.spacetime.hasFDerivAt.comp x hd).fderiv (axis i)
    have he' : mvfderiv I f.Y p v = Einstein.spacetime (fderiv ℝ k x (axis i),axis i) :=
      hh.symm.trans he
    rw [← Einstein.spacetime_time,← Einstein.spacetime_space i,← map_smul,← map_add]
    simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,smul_zero,add_zero,zero_add] using!
      he'
  have hi := (ext.data _ (Crossing.ball_subset_edge (he _ hx))).r1
  have hn := h.denominator_pos d.axis hi
  apply (eq_div_iff hn.ne').mpr
  have hh := h.normal_pairing hi v
  rw [hv,map_add,map_smul,smul_eq_mul,ht,mul_zero] at hh
  rw [mul_neg]
  exact neg_eq_iff_add_eq_zero.mpr hh

include br in
theorem strip_estimates (hv : R.V = cylinder a 6) {s : ℝ} (hs : s ∈ Icc 0 T)
    {x : X} (hx : x ∈ ball (0:X) 3) :
    |κ (s,x)| < ε ∧ ‖fderiv ℝ (fun y => κ (s,y)) x‖ < ε ∧
      ‖pushedNormal I g t f.Y (φ (s,x)) - axis 0‖ ≤ 1/100 := by
  let N := fun q => ‖pushedNormal I g t f.Y q - axis 0‖
  let Y := fun q => |f.Y q 0|
  let p := φ (s,x)
  have hz := strip_subset ctrl (show (s,x) ∈ strip T from ⟨hs,hx⟩)
  have hr := br.radius_data ctrl.radius_pos
  have H (r : ℝ) (ht : r ∈ Ioc 0 T) : N (ψ (r,x)) ≤ rate A B * T ∧ Y (ψ (r,x)) ≤ 2*T := by
    have hm := strip_subset ctrl (show (r,x) ∈ strip T from ⟨Ioc_subset_Icc_self ht,hx⟩)
    have hh := ctrl.estimates br (show (r,x) ∈ graphDomain 0 T (radius 4 5 T) from ⟨ht,hm.2⟩)
    have hn : 0 ≤ rate A B := by linarith [rate_lower ctrl.acc ctrl.one]
    exact ⟨hh.1.trans (mul_le_mul_of_nonneg_left (sub_le_self T ht.1.le) hn),
      hh.2.trans (mul_le_mul_of_nonneg_left (sub_le_self T ht.1.le) (by norm_num))⟩
  have hh : N p ≤ rate A B * T ∧ Y p ≤ 2*T := by
    rcases hs.1.eq_or_lt with h₀|h₀
    · subst s
      have hlim := ext.limit x (mem_closedBall_zero_iff.mpr hz.2.le)
      have hn : Continuous N := ((h.pushedNormal_continuous f.solution.smooth).sub continuous_const).norm
      have hy : Continuous Y :=
        ((EuclideanSpace.proj (0:Fin 4) : Target →L[ℝ] ℝ).continuous.comp f.solution.smooth.continuous).abs
      have he := (Ioc_mem_nhdsGT h.lt : Ioc 0 T ∈ 𝓝[>] (0:ℝ))
      exact ⟨le_of_tendsto (hn.continuousAt.tendsto.comp hlim) (eventually_of_mem he fun r h' => (H r h').1),
        le_of_tendsto (hy.continuousAt.tendsto.comp hlim) (eventually_of_mem he fun r h' => (H r h').2)⟩
    · have hp : p = ψ (s,x) := ext.old (show (s,x) ∈ graphDomain 0 T (radius 4 5 T)
        from ⟨⟨h₀,hs.2⟩,hz.2⟩)
      rw [hp]
      exact H s ⟨h₀,hs.2⟩
  obtain ⟨_,_,he,hN,h₁,h₂,_⟩ := delta_estimates ctrl.height ctrl.error ctrl.acc ctrl.one h.lt.le ctrl.short
  have hn : N p ≤ 1/100 := hh.1.trans (by linarith)
  have hy : f.Y p ∈ R.V := d.subV (ext.data _ (Crossing.ball_subset_edge hz)).r1.mem
  have hb := metric_increment ctrl hv hy
  have hd := Bounds.slope (ctrl.metric _ hy) (ctrl.row _ (ctrl.base _ hy) rfl)
    (ctrl.close _ hy) hn hb _ (height_partial ctrl ext hs hx)
  have hm := mul_le_mul_of_nonneg_left hh.2 (zero_le_one.trans ctrl.one)
  refine ⟨?_,hd.trans_lt ?_,hn⟩
  · have hq : f.Y p 0 = κ (s,x) := congrArg (fun y : Target => y 0) (ext.on_ball.value _ hz)
    rw [← hq]
    exact hh.2.trans_lt he
  · change 2 * (8 * N p + B * Y p) < ε
    linarith only [hh.1,hm,h₁,h₂]

end SmallGraph
end Curvature.Registration
