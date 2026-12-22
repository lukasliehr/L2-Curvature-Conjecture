import Curvature.Geometry.TimeCut.Composition
import Curvature.Optical.NormalizedPhase.Manifold.Slab

/-!
# Restricting the interval product to a smaller interval

For Lemma `st:fd119-1:reference-cut`. The inclusion `K × ℝ³ → J × ℝ³` over `K ⊆ J` is affine
in the product charts, also where K has an endpoint in the interior of J. It has invertible
differential, so the metric, clock normal and curvature of a normal product restrict to the cut.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Space)
open NormalData (Event)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "𝓔" => 𝓘(ℝ,Event)

namespace ReferenceCut

variable {K J : Time.Domain} (hK : K.carrier ⊆ J.carrier)

/-- The inclusion of the cut. -/
def cut : K × Space → J × Space := Prod.map (K.inclusion hK) id

theorem incl_cut (q : K × Space) : incl (cut hK q) = incl q := rfl

theorem cut_extensions : HasChartExtensions A A (cut hK) := by
  intro q a b ha hb
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp (J.preferred b.1).open_source
  have hs (z : J × Space) : z ∈ (extChartAt A b).source ↔ (incl z).1 ∈ V := by
    rw [mem_source,← he]
    rfl
  have hc : Continuous fun z => (bwd a z).1 := continuous_fst.comp (bwd_smooth a).continuous
  refine ⟨fwd b ∘ bwd a,(fun z => (bwd a z).1) ⁻¹' V,hV.preimage hc,?_,
    ((fwd_smooth b).comp (bwd_smooth a)).contDiffOn,fun z hz hU => ?_,fun z hz hU => ?_⟩
  · rw [mem_preimage,bwd_chart ha,← incl_cut hK]
    exact (hs _).mp hb
  · rw [mem_preimage,bwd_chart hz] at hU
    exact (hs _).mpr hU
  · rw [mem_preimage,bwd_chart hz] at hU
    change fwd b (bwd a (extChartAt A a z)) = extChartAt A b (cut hK z)
    rw [bwd_chart hz,chart_apply ((hs _).mpr hU)]
    rfl

theorem cut_smooth : ContMDiff A A ∞ (cut hK) := K.product_inclusion hK

theorem cut_deriv (q : K × Space) (v : TangentSpace A q) :
    dι (cut hK q) (mfderiv A A (cut hK) q v) = dι q v :=
  (mfderiv_comp_apply q (incl_smooth.mdifferentiable (by simp) (cut hK q))
    ((cut_smooth hK).mdifferentiable (by simp) q) v).symm

theorem cut_invertible (q : K × Space) : (mfderiv A A (cut hK) q).IsInvertible := by
  obtain ⟨e,he⟩ := incl_invertible (cut hK q)
  obtain ⟨f,hf⟩ := incl_invertible q
  refine ⟨f.trans e.symm,ContinuousLinearMap.ext fun v => e.injective ?_⟩
  have h := cut_deriv hK q v
  rw [← he,← hf] at h
  change e (e.symm (f v)) = _
  rw [e.apply_symm_apply]
  exact h.symm

end ReferenceCut

namespace NormalizedPhase.Product

open ReferenceCut

variable {τ m : ℝ} {I : Set ℝ} (P : Product τ m I) {K : Time.Domain} (hK : K.carrier ⊆ I)

/-- The spacetime metric on the cut over K. -/
def cutField : BilinearField A (K × Space) :=
  inducedField A A (cut (J := P.domain) hK) P.field

/-- The clock on the cut. -/
def cutClock (K : Time.Domain) (q : K × Space) : ℝ := q.1.val

theorem cutField_iso (q : K × Space) (u v : TangentSpace A q) : P.cutField hK q u v =
    P.field (cut (J := P.domain) hK q) (mfderiv A A (cut (J := P.domain) hK) q u)
      (mfderiv A A (cut (J := P.domain) hK) q v) := rfl

theorem cutField_apply (q : K × Space) (u v : TangentSpace A q) :
    P.cutField hK q u v = P.metric (incl q) (dι q u) (dι q v) := by
  rw [cutField_iso,field_apply,cut_deriv,cut_deriv]
  rfl

theorem cut_metric : SmoothMetric A (P.cutField hK) := by
  refine smooth_inducedField P.lorentzian.toSmoothMetric
    ((cut_smooth (J := P.domain) hK).mdifferentiable (by simp)) (cut_extensions hK) ?_
  intro p v w he
  apply (cut_invertible (J := P.domain) hK p).injective
  apply P.lorentzian.nondegenerate
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨u,rfl⟩ := (cut_invertible (J := P.domain) hK p).surjective z
  exact DFunLike.congr_fun he u

theorem cut_lorentzian : IsLorentzian A (P.cutField hK) := by
  refine ⟨P.cut_metric hK,P.lorentzian.dim,fun p => ?_⟩
  obtain ⟨L,hL⟩ := cut_invertible (J := P.domain) hK p
  obtain ⟨b,hb⟩ := P.lorentzian.frame (cut hK p)
  refine ⟨b.map L.symm.toLinearEquiv,fun i j => ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply,cutField_iso,← hL,Module.Basis.map_apply,
    Module.Basis.map_apply]
  change P.field _ (L (L.symm (b i))) (L (L.symm (b j))) = _
  rw [L.apply_symm_apply,L.apply_symm_apply]
  exact hb i j

theorem cut_clock : SmoothScalar A (cutClock K) := smooth_scalar (J := K) fun _ _ =>
  ⟨univ,Prod.fst,isOpen_univ,mem_univ _,contDiff_fst.contDiffOn,EventuallyEq.rfl⟩

theorem cut_mdiff : MDifferentiable A A (cut (J := P.domain) hK) :=
  (cut_smooth (J := P.domain) hK).mdifferentiable (by simp)

variable (q : K × Space)

theorem cut_clockSquare :
    clockSquare A (P.cutField hK) (cutClock K) q = -((P.n (incl q))⁻¹)^2 :=
  ((P.cut_metric hK).clockSquare_map P.lorentzian.toSmoothMetric (P.cut_mdiff hK)
    (cut_extensions hK) rfl (P.cutField_iso hK) P.smooth_clock (fun _ => rfl) q).trans
      (P.clock_square _)

theorem cut_timelike : clockSquare A (P.cutField hK) (cutClock K) q < 0 := by
  rw [cut_clockSquare]
  exact neg_neg_of_pos (pow_pos (inv_pos.mpr (P.n_pos ⟨hK q.1.property,mem_univ _⟩)) 2)

theorem cut_lapse : Curvature.lapse A (P.cutField hK) (cutClock K) q = P.n (incl q) :=
  ((P.cut_metric hK).lapse_map P.lorentzian.toSmoothMetric (P.cut_mdiff hK)
    (cut_extensions hK) rfl (P.cutField_iso hK) P.smooth_clock (fun _ => rfl) q).trans
      (P.lapse_eq _)

theorem cut_normal : dι q (normal A (P.cutField hK) (cutClock K) q) = P.T (incl q) := by
  have h := (P.cut_metric hK).normal_map (t := cutClock K) P.lorentzian.toSmoothMetric
    (P.cut_mdiff hK) (cut_extensions hK) rfl (P.cutField_iso hK) P.smooth_clock (fun _ => rfl) q
  exact (cut_deriv (J := P.domain) hK q _).symm.trans
    ((congrArg (dι (cut (J := P.domain) hK q)) h).trans (P.normal_eq _))

/-- The normal velocity `nT` is `∂_t`. -/
theorem cut_velocity :
    dι q (normalVelocity A (P.cutField hK) (cutClock K) q) = ((1:ℝ),(0:Space)) := by
  have hn := (P.n_pos (p := incl q) ⟨hK q.1.property,mem_univ _⟩).ne'
  rw [normalVelocity,map_smul,cut_normal,cut_lapse,T]
  ext1
  · exact mul_inv_cancel₀ hn
  · exact smul_zero _

/-- Ricci flatness at the points of the cut gives Ricci flatness of the restricted metric. -/
theorem cut_vacuum
    (hR : P.lorentzian.toSmoothMetric.VacuumOn {q | P.clock q ∈ K.carrier}) :
    (P.cut_lorentzian hK).toSmoothMetric.Vacuum := by
  intro p
  ext v
  rw [(P.cut_metric hK).ricciJet_map P.lorentzian.toSmoothMetric (P.cut_mdiff hK)
    (cut_extensions hK) rfl (P.cutField_iso hK),hR (cut hK p) p.1.property]
  rfl

end NormalizedPhase.Product

end Curvature.Optical
