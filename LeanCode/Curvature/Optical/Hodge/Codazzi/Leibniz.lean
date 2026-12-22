import Curvature.Optical.Hodge.Codazzi.Trace

/-!
# Product rule for the weighted section form

Split K into its trace-free part and a scalar multiple of the
parallel metric. These identities use only the section connection,
so the argument at a time cap is unchanged.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)
open SectionCurl.Commutator (tensor slice_smooth Γ)
open Tensor (oneFormEquiv)
open Chart (Form)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {e : Basis₂}

local notation "C" => ClosedData.cylinder 0 s X
local notation "J₀" => Time.Domain.closedInterval G.d.lt

theorem τ_smooth : ContDiffOn ℝ ∞ G.τ C := fun _ hz => (G.tau_ext hz).regular hz

theorem traceK_smooth : ContDiffOn ℝ ∞ G.traceK C := G.n_smooth.mul G.τ_smooth

theorem dP_eval (f : ℝ × X → ℝ) (z : ℝ × X) (a : X) :
    oneFormEquiv X (dP f z) a = fderiv ℝ (SectionCurl.Commutator.slice f z.1) z.2 a :=
  BroadFace.Chart.dP_apply _ _ _

theorem dn_eq (hz : z ∈ C) (a : X) :
    oneFormEquiv X (dP G.n z) a = G.n z * oneFormEquiv X (G.v z) a := by
  have hn := G.P.n_pos (G.on_face hz)
  have he := ((Real.hasDerivAt_log hn.ne').comp_hasFDerivAt z.2
    (((slice_smooth (J := J₀) G.n_smooth hz.1).differentiable (by simp)) z.2).hasFDerivAt).fderiv
  rw [v,dP_eval,dP_eval]
  change _ = _ * fderiv ℝ (Real.log ∘ (SectionCurl.Commutator.slice G.n z.1)) z.2 a
  rw [he,smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hn.ne']

theorem tr_K_dP (hz : z ∈ C) : dP (G.tr G.K) z = dP G.traceK z := by
  have he : (fun y => G.tr G.K (z.1,y)) = (fun y => G.traceK (z.1,y)) :=
    funext fun _ => G.tr_K (ClosedData.mem hz.1)
  rw [dP,BroadFace.Chart.dP,he]
  rfl

theorem spatial_scale {F : ℝ × X → Form X} {f : ℝ × X → ℝ}
    (hF : ContDiffOn ℝ ∞ F C) (hf : ContDiffOn ℝ ∞ f C)
    (hz : z ∈ C) (a b c : X) :
    bilinear (G.spatial (tensor (fun y => f y • F y)) hz.1 z.2 a) b c =
      f z * bilinear (G.spatial (tensor F) hz.1 z.2 a) b c +
      oneFormEquiv X (dP f z) a * F z b c := by
  have h₁ := (slice_smooth (J := J₀) hF hz.1).differentiable (by simp) z.2
  have h₂ := (slice_smooth (J := J₀) hf hz.1).differentiable (by simp) z.2
  rw [G.form_derivative (F := fun y => f y • F y) (hf.smul hF) hz,G.form_derivative hF hz,dP_eval,
    show SectionCurl.Commutator.slice (fun y => f y • F y) z.1 = fun y => SectionCurl.Commutator.slice f z.1 y • SectionCurl.Commutator.slice F z.1 y from rfl,
    fderiv_fun_smul h₂ h₁]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.smulRight_apply,SectionCurl.Commutator.slice]
  ring

theorem spatial_K (hz : z ∈ C) (a b c : X) :
    bilinear (G.spatial G.K hz.1 z.2 a) b c =
      G.n z * bilinear (G.spatial G.χ hz.1 z.2 a) b c +
        oneFormEquiv X (dP G.n z) a * bilinear (G.χ z) b c := by
  rw [G.K_tensor,χ,G.P.χ_apply]
  exact G.spatial_scale G.second_smooth G.n_smooth hz a b c

def weightedForm (z : ℝ × X) : Form X := G.KForm z - (1/2:ℝ) • (G.traceK z • G.γ z)

theorem weighted_smooth : ContDiffOn ℝ ∞ G.weightedForm C :=
  G.KForm_smooth.sub ((G.traceK_smooth.smul G.γ_smooth).const_smul _)

theorem weighted_tensor : G.weighted = tensor G.weightedForm := by
  funext y
  apply SectionCurl.Commutator.tensor_eq (F := G.weighted) (z := y)
  intro v w
  rw [weighted,show bilinear (G.n y • G.h y) v w = G.n y * bilinear (G.h y) v w from
    SectionCurl.K_apply _ _ _ _,G.h_apply,χ,G.P.χ_apply]
  simp only [weightedForm,KForm,traceK,sub_apply,smul_apply,smul_eq_mul]
  ring

theorem spatial_weighted (hz : z ∈ C) (a b c : X) :
    bilinear (G.spatial G.weighted hz.1 z.2 a) b c =
      bilinear (G.spatial G.K hz.1 z.2 a) b c -
        1/2 * oneFormEquiv X (dP G.traceK z) a * G.γ z b c := by
  have hf := (slice_smooth (J := J₀) G.traceK_smooth hz.1).differentiable (by simp) z.2
  have hg := (slice_smooth (J := J₀) G.γ_smooth hz.1).differentiable (by simp) z.2
  have hk := (slice_smooth (J := J₀) G.KForm_smooth hz.1).differentiable (by simp) z.2
  have hγ := (G.P.commutator_metric.chart hz.1).compatible (mem_univ z.2) a b c
  rw [G.K_tensor,G.weighted_tensor,G.form_derivative G.weighted_smooth hz,
    G.form_derivative G.KForm_smooth hz,dP_eval]
  have hw : SectionCurl.Commutator.slice G.weightedForm z.1 =
      SectionCurl.Commutator.slice G.KForm z.1 -
      (1/2:ℝ) • (SectionCurl.Commutator.slice G.traceK z.1 •
        SectionCurl.Commutator.slice G.γ z.1) := rfl
  rw [hw,fderiv_sub hk ((hf.smul hg).const_smul _),
    fderiv_const_smul (hf.smul hg),fderiv_smul hf hg]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.smulRight_apply,
    weightedForm,SectionCurl.Commutator.Γ,SectionCurl.Commutator.slice] at hγ ⊢
  rw [hγ]
  ring

theorem weighted_divergence (hz : z ∈ C) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (v : X) :
    G.divergence G.K hz.1 z.2 e v - oneFormEquiv X (dP (G.tr G.K) z) v =
      G.divergence G.weighted hz.1 z.2 e v -
        1/2 * oneFormEquiv X (dP G.traceK z) v := by
  have hu : (∑ i, oneFormEquiv X (dP G.traceK z) (e i) * G.γ z (e i) v) =
      oneFormEquiv X (dP G.traceK z) v := by
    conv_rhs => rw [← e.sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← he.coord,G.P.γ_symm (G.on_face hz),mul_comm]
    rfl
  simp only [divergence,G.spatial_weighted hz,G.tr_K_dP hz,Finset.sum_sub_distrib,
    mul_assoc,← Finset.mul_sum,hu]
  ring

end Curvature.Optical.Hodge.Geometry
