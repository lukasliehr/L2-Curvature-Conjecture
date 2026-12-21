import Curvature.Registration.Crossing.Containment.Basic

/-!
# Normal containment and compactness below the midpoint

For `sc:registration:crossing-cap`, the affine radius grows faster
than the registered spatial velocity. Apply the ball-flow estimate
from any parameter point to the terminal time. Below the midpoint
the positive difference of speeds gives one strictly smaller closed
ball at the terminal time.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing
open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Model)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Y : M → Einstein.X} {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {ψ : Model → M} {η : Model → ℝ}
    {R₀ Cb b T Γ C : ℝ}


variable (P : Physical I g J t F 0 T γ) (hs : P.Smooth)
    (hY : ContMDiff I B ∞ Y) (he : HasChartExtensions I B Y) (h₀ : FutureAxis G N₀ U₁)
    (hr : Radius R₀ Cb b T) (hC : C < Cb)
    (gr : Graph I g t Y G N₀ U₁ b T (radius R₀ Cb T) ψ η)
    (hb : Bounds I g t Y G N₀ Q Γ C ψ (graphDomain b T (radius R₀ Cb T)))

include P hs hY he h₀ hr hC gr hb

theorem normal_line {z : Model} (hz : z ∈ graphDomain b T (radius R₀ Cb T)) :
    let a := P.param.label (ψ z)
    F (z.1,a) = ψ z ∧ ∀ s ∈ Icc z.1 T,
      (s,spatial Y (F (s,a))) ∈ graphDomain b T (radius R₀ Cb T) ∧ ψ (s,spatial Y (F (s,a))) = F (s,a) ∧
        ‖spatial Y (F (s,a)) - z.2‖ ≤ C * |s-z.1| := by
  intro a
  let q := fun r => F (r,a)
  have heq : F (z.1,a) = ψ z := by
    have hu := P.param.homeo.apply_symm_apply (ψ z)
    change F ((P.param.homeo.symm (ψ z)).1.val,a) = ψ z at hu
    rwa [P.param.fst_inverse,gr.time z hz] at hu
  refine ⟨heq,fun s hs' => ?_⟩
  have B' := gr.ballSection P hs hY he h₀ hz.1.1
  have hsub : uIcc z.1 s ⊆ Icc z.1 T := by
    rw [uIcc_of_le hs'.1]
    exact Icc_subset_Icc_right hs'.2
  have hJ : uIcc z.1 s ⊆ J.carrier := by
    rw [P.interval]
    exact hsub.trans (Icc_subset_Icc_left (hr.lower.1.trans hz.1.1.le))
  have hd : MDifferentiable I S (spatial Y) := (spatial_smooth hY).mdifferentiable (by simp)
  have hsp (r : ℝ) (hr' : r ∈ uIcc z.1 s) :
      ‖z.2‖ + C * |r-z.1| < radius R₀ Cb T r := by
    have hle := (hsub hr').1
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hx : ‖z.2‖ < radius R₀ Cb T z.1 := hz.2
    unfold radius at hx ⊢
    linarith [mul_le_mul_of_nonneg_right hC.le (sub_nonneg.mpr hle)]
  have hh := B'.trajectory (left_mem_Icc.mpr hz.1.2) hs' hz.2 hr.continuous.continuousOn
    ((P.param.orbit a).path.continuousOn.mono hJ)
    (fun r hr' => P.param.level _ (hJ hr') a) heq
    (fun _ hr' => (P.coordinate_velocity hd a (hJ hr')).mono hJ)
    (fun r hr' hin hq => by
      have hv := hb.velocity P
        (ball_subset_graph hz.1.1 (show (r,spatial Y (q r)) ∈ ballDomain z.1 T (radius R₀ Cb T) from
          ⟨hsub hr',hin⟩))
      change ψ (r,spatial Y (q r)) = q r at hq
      rw [hq] at hv
      exact hv)
    hsp
  exact ⟨⟨⟨hz.1.1.trans_le hs'.1,hs'.2⟩,hh.1⟩,hh.2⟩

theorem lower_compact : IsCompact (closure (lowerBranch b T (radius R₀ Cb T) ψ)) := by
  let r := R₀ - (Cb-C) * (T - (b+T)/2)
  have hr' : r < radius R₀ Cb T T := by
    have ht := hr.lower.2
    have hh := mul_pos (sub_pos.mpr hC) (show 0 < T - (b+T)/2 by linarith)
    unfold r radius
    linarith
  let K := (fun x => ψ (T,x)) '' closedBall (0:X) r
  have hk : IsCompact K := by
    apply (isCompact_closedBall (0:X) r).image_of_continuousOn
    refine gr.continuous.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro x hx
    have hx' : ‖x‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
    exact ⟨⟨hr.lower.2,le_rfl⟩,hx'.trans_lt hr'⟩
  have hl : Continuous P.param.label := P.param.homeo.symm.continuous.snd
  letI : CompactSpace J := isCompact_iff_compactSpace.mp (by rw [P.interval]; exact isCompact_Icc)
  have hc := (isCompact_univ (X := J)).prod (hk.image hl)
  have hh := hc.image P.param.homeo.continuous
  refine IsCompact.of_isClosed_subset hh isClosed_closure (closure_minimal ?_ hh.isClosed)
  rintro _ ⟨z,⟨hz,hs'⟩,rfl⟩
  let a := P.param.label (ψ z)
  have hv := normal_line P hs hY he h₀ hr hC gr hb hz
  obtain ⟨_,heq,hbound⟩ := hv.2 T (right_mem_Icc.mpr hz.1.2)
  have hta : ‖spatial Y (F (T,a))‖ < r := by
    have hle : ‖spatial Y (F (T,a))‖ - ‖z.2‖ ≤ C * |T-z.1| :=
      (norm_sub_norm_le _ _).trans hbound
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1.2)] at hle
    have hx : ‖z.2‖ < radius R₀ Cb T z.1 := hz.2
    have hgap := mul_le_mul_of_nonneg_left (show z.1 ≤ (b+T)/2 from hs') (sub_pos.mpr hC).le
    unfold r
    unfold radius at hx
    linarith
  have ha : F (T,a) ∈ K :=
    ⟨spatial Y (F (T,a)),by simpa only [Metric.mem_closedBall,dist_zero_right] using hta.le,heq⟩
  have hT : T ∈ J.carrier := by rw [P.interval]; exact right_mem_Icc.mpr P.lt.le
  have hz' : z.1 ∈ J.carrier := by rw [← gr.time z hz]; exact P.space.slab.values _
  refine ⟨(⟨z.1,hz'⟩,a),⟨mem_univ _,?_⟩,hv.1⟩
  exact ⟨_,ha,P.param.label_map ⟨T,hT⟩ a⟩

end Curvature.Registration.Crossing
