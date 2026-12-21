import Curvature.Registration.ReferenceSlab.Phase

/-!
# Joint smoothness of optical directions

In `st:fd188-1:unit-atoms`, differentiate the single joint phase
in a smooth frame direction, holding the angle fixed. The resulting
scalar is jointly smooth up to both caps. The same frame then gives
the spatial field and its joint smoothness by finite summation.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Bundle
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.UnitPhase

open Harmonic (X)
open Angular (Sphere)
local notation "A" => 𝓡∂ 4
local notation "U" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
variable {terminal : Bool} {R : UnitSlab terminal}
    (P : UnitPhase R)

theorem frame_derivative (i : Slot) : SmoothScalar U
    (fun z : Sphere × R.M => Connection.D A (R.C.e i) (P.u z.1) z.2) := by
  rintro ⟨θ,p⟩ ⟨w,a⟩ hp
  obtain ⟨f,D,H⟩ := P.smooth_extension _ _ hp
  rw [extChartAt_prod] at hp
  obtain ⟨Y,V,hY⟩ := R.C.smooth i p a hp.2
  have hm := H.mem
  rw [extChartAt_prod] at hm
  let G := fun z : E₂ × E₄ => fderiv ℝ f z (0,Y z.2)
  refine ⟨G,D ∩ Prod.snd ⁻¹' V,H.isOpen.inter (hY.isOpen.preimage continuous_snd),
    ?_,?_,?_⟩
  · rw [extChartAt_prod]
    exact ⟨hm,hY.mem⟩
  · exact ((H.smooth.fderiv_of_isOpen H.isOpen (by simp)).mono inter_subset_left).clm_apply
      (contDiffOn_const.prodMk (hY.smooth.comp contDiffOn_snd inter_subset_right))
  · rintro ⟨φ,q⟩ hq hu
    rw [extChartAt_prod] at hq hu ⊢
    let J := fun y : E₄ => (extChartAt (𝓡 2) w φ,y)
    have hc : ContDiff ℝ ∞ J := contDiff_const.prodMk contDiff_id
    have Hq : ScalarRepresentative A (P.u φ) a q (f ∘ J) (J ⁻¹' D) := by
      refine ⟨H.isOpen.preimage hc.continuous,hu.1,H.smooth.comp hc.contDiffOn
        (mapsTo_preimage _ _),fun s hs hz => ?_⟩
      have hh := H.agrees (φ,s)
      rw [extChartAt_prod] at hh
      exact hh ⟨hq.1,hs⟩ hz
    have hD := ((H.smooth.contDiffAt (H.isOpen.mem_nhds hu.1)).differentiableAt (by simp))
    change DifferentiableAt ℝ f (J (extChartAt A a q)) at hD
    have hJ : HasFDerivAt J (ContinuousLinearMap.inr ℝ E₂ E₄) (extChartAt A a q) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    change fderiv ℝ f (J (extChartAt A a q)) (0,Y (extChartAt A a q)) =
      mvfderiv A (P.u φ) q (R.C.e i q)
    rw [Hq.deriv hq.2 hu.1,(hD.hasFDerivAt.comp _ hJ).fderiv,hY.eval hq.2 hu.2]
    rfl

theorem b_extension : SmoothScalar U (Function.uncurry P.b) := by
  let F := fun z : Sphere × R.M => -Connection.D A (R.C.e 0) (P.u z.1) z.2
  have hf : SmoothScalar U F := (P.frame_derivative 0).neg
  have he (z : Sphere × R.M) : F z = (P.b z.1 z.2)⁻¹ := by
    unfold F
    rw [R.C.e_zero]
    exact (congrArg Neg.neg (P.time z.1 z.2)).trans (neg_neg _)
  have he' : Function.uncurry P.b = fun z => (F z)⁻¹ := funext fun z => by rw [he,inv_inv]; rfl
  rw [he']
  exact hf.unary isOpen_Ioi (fun z => by rw [he]; exact inv_pos.mpr (P.positive _ _))
    (contDiffOn_id.inv (fun _ hz => ne_of_gt hz))

theorem smooth_b : ContMDiff U S ∞ (Function.uncurry P.b) :=
  Coarea.scalar_contMDiff P.b_extension

theorem N_frame (θ : Sphere) (p : R.M) :
    P.N θ p = ∑ i : Spatial, (P.b θ p * Connection.D A (R.C.e i.succ) (P.u θ) p) •
      R.C.e i.succ p := by
  have h0 : R.g p (P.N θ p) (R.C.e 0 p) = 0 := by
    rw [R.C.e_zero,R.C.metric.symm]
    exact P.normal θ p
  have h (i : Spatial) : R.g p (P.N θ p) (R.C.e i.succ p) =
      P.b θ p * Connection.D A (R.C.e i.succ) (P.u θ) p := by
    have hg : R.g p (R.T p) (R.C.e i.succ p) = 0 := by
      rw [UnitSlab.T,← R.C.e_zero,R.C.gram,if_neg (Ne.symm (Fin.succ_ne_zero i))]
    rw [Connection.D,P.differential,L,map_add,add_apply,hg,zero_add,
      mul_inv_cancel_left₀ (P.positive θ p).ne']
  have hh := R.C.decompose p (P.N θ p)
  simpa only [Fin.sum_univ_succ,h0,h,mul_zero,zero_smul,zero_add,Connection.sign_succ,one_mul]
    using hh

theorem N_extension (z w : Sphere × R.M) (hz : z ∈ (extChartAt U w).source) :
    ∃ (F : E₂ × E₄ → E₄) (D : Set (E₂ × E₄)), IsOpen D ∧ extChartAt U w z ∈ D ∧
      ContDiffOn ℝ ∞ F D ∧ ∀ y ∈ (extChartAt U w).source, extChartAt U w y ∈ D →
        F (extChartAt U w y) = chartD A w.2 y.2 (P.N y.1 y.2) := by
  let f (i : Spatial) (y : Sphere × R.M) :=
    P.b y.1 y.2 * Connection.D A (R.C.e i.succ) (P.u y.1) y.2
  have hh (i : Spatial) : SmoothScalar U (f i) :=
    P.b_extension.mul (P.frame_derivative i.succ)
  let T (s : Finset Spatial) := fun y : Sphere × R.M =>
    ∑ i ∈ s, f i y • chartD A w.2 y.2 (R.C.e i.succ y.2)
  have he (y : Sphere × R.M) : chartD A w.2 y.2 (P.N y.1 y.2) = T Finset.univ y := by
    rw [P.N_frame,map_sum]
    simp only [map_smul]
    rfl
  simp_rw [he]
  generalize (Finset.univ : Finset Spatial) = s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,univ,isOpen_univ,trivial,contDiffOn_const,by simp [T]⟩
  | @insert i s hi ih =>
    obtain ⟨G,V,ho,hm,hg,hG⟩ := ih
    obtain ⟨a,D,ha⟩ := hh i z w hz
    have hz' := hz
    rw [extChartAt_prod] at hz'
    obtain ⟨Y,W,hY⟩ := R.C.smooth i.succ z.2 w.2 hz'.2
    refine ⟨fun x => a x • Y x.2 + G x,(D ∩ Prod.snd ⁻¹' W) ∩ V,
      (ha.isOpen.inter (hY.isOpen.preimage continuous_snd)).inter ho,⟨⟨ha.mem,?_⟩,hm⟩,
      ((ha.smooth.mono (fun _ hx => hx.1.1)).smul
        (hY.smooth.comp contDiffOn_snd (fun _ hx => hx.1.2))).add (hg.mono inter_subset_right),
      fun y hy hu => ?_⟩
    · rw [extChartAt_prod]
      exact hY.mem
    · dsimp only
      rw [ha.agrees y hy hu.1.1,hG _ hy hu.2]
      simp only [T,Finset.sum_insert hi]
      rw [extChartAt_prod] at hy hu ⊢
      change f i y • Y (extChartAt A w.2 y.2) + _ = _
      rw [hY.eval hy.2 hu.1.2]
      rfl

theorem smooth_optical : P.Smooth := by
  refine ⟨P.smooth_b,?_⟩
  intro z
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd,?_⟩
  obtain ⟨F,V,ho,hm,hf,he⟩ := P.N_extension z z (mem_extChartAt_source _)
  have hc := (hf.contDiffAt (ho.mem_nhds hm)).contMDiffAt
  refine (hc.comp z contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := U) z,
    (continuousAt_extChartAt (I := U) z).preimage_mem_nhds (ho.mem_nhds hm)]
      with y hy hv
  rw [Function.comp_apply,he _ hy hv]
  rw [extChartAt_prod] at hy
  let e := trivializationAt E₄ (TangentSpace (𝓡∂ 4)) z.2
  have he' : y.2 ∈ e.baseSet := by
    change y.2 ∈ (chartAt _ z.2).source
    rw [← extChartAt_source (𝓡∂ 4)]
    exact hy.2
  change (e ⟨y.2,P.N y.1 y.2⟩).2 = _
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ he',
    TangentBundle.continuousLinearMapAt_trivializationAt (show y.2 ∈ (chartAt _ z.2).source from he')]
  rfl

end Curvature.Registration.UnitPhase
