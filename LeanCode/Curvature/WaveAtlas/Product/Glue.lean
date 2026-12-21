import Curvature.WaveAtlas.Product.Differential
import Curvature.WaveAtlas.GlueCharts.Metrics
import Curvature.WaveAtlas.Local.Zero

/-!
# Gluing the normal coordinate expressions

For Lemma 132.24, first glue the bilinear fields. The equalities
on overlaps are those of the intrinsic pullbacks on the original
manifold. Smoothness is obtained from the wave coefficients on
the actual open chart domains.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Einstein (point spacetime spacePart)
open NormalFoliation (box box_source box_target box_atlas time)
open NormalFoliation.Data (timeField)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {r R a Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}

structure Split (G : BilinearField A₄ (OpenSlab a Y)) : Prop where
  smooth : SmoothMetric A₄ G
  negative : ∀ p, G p (timeField X p) (timeField X p) < 0
  positive : ∀ p, ∀ v : TangentSpace S p.2, v ≠ 0 → 0 < G p (0,v) (0,v)
  block : ∀ p u v, G p u v =
    G p (timeField X p) (timeField X p) * (u : ℝ × X).1 * (v : ℝ × X).1 +
      G p (0,(u : ℝ × X).2) (0,(v : ℝ × X).2)

namespace PatchFamily

variable [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {P : Input L A Λ M B} {C : Cutoffs L}
    (Q : PatchFamily P C T J)

def proposal (ha : 0 < a) (α : A) (i : L.Patches) : BilinearField A₄ (OpenSlab a Y) :=
  fun p =>
    let D := mvfderiv A₄ (Q.chart a ha α i) p
    (D.precomp ℝ).comp ((Einstein.metric (Q.G α i) (Q.chart a ha α i p)).comp D)

def Agrees (ha : 0 < a) (α : A) (G : BilinearField A₄ (OpenSlab a Y)) : Prop :=
  ∀ i p, p.2 ∈ L.U i → G p = Q.proposal ha α i p

open scoped Curvature.WaveAtlas.Local in
def Overlap (a : ℝ) (α : A) : Prop :=
  ∀ i j (p : OpenSlab a Y), p.2 ∈ L.U i → p.2 ∈ L.U j →
    ∀ u v : TangentSpace A₄ (place p),
      Einstein.metric (Q.G α i) (Q.local_map α i (place p))
          (mvfderiv A₄ (Q.local_map α i) (place p) u)
          (mvfderiv A₄ (Q.local_map α i) (place p) v) =
        Einstein.metric (Q.G α j) (Q.local_map α j (place p))
          (mvfderiv A₄ (Q.local_map α j) (place p) u)
          (mvfderiv A₄ (Q.local_map α j) (place p) v)

open scoped Curvature.WaveAtlas.Local in
theorem proposal_eq (ha : 0 < a) (hT : 2*a < T) (α : A) (i : L.Patches)
    (p : OpenSlab a Y) (hp : p.2 ∈ L.U i) (u v : TangentSpace A₄ p) :
    Q.proposal ha α i p u v = Einstein.metric (Q.G α i) (Q.local_map α i (place p))
      (mvfderiv A₄ (Q.local_map α i) (place p) (mfderiv A₄ A₄ place p u))
      (mvfderiv A₄ (Q.local_map α i) (place p) (mfderiv A₄ A₄ place p v)) := by
  have hd := ((Q.local_map_smooth α i).contMDiffAt ((isOpen_Ioo.prod
    (L.θ i).open_source).mem_nhds (show place p ∈ Ioo (-T) T ×ˢ (L.θ i).source from
      ⟨mem_time hT p.1,hp.1⟩))).mdifferentiableAt (by simp)
  have he (w : TangentSpace A₄ p) :
      mvfderiv A₄ (Q.chart a ha α i) p w =
        mvfderiv A₄ (Q.local_map α i) (place p) (mfderiv A₄ A₄ place p w) :=
    mfderiv_comp_apply p hd (place_smooth.mdifferentiable (by simp) p) w
  exact congrArg₂ (Einstein.metric (Q.G α i) (Q.local_map α i (place p)) · ·) (he u) (he v)

theorem glue (ha : 0 < a) (hT : 2*a < T) (α : A) (he : Q.Overlap a α) :
    ∃ G, Q.Agrees ha α G := by
  have hcov (p : OpenSlab a Y) : ∃ i, p.2 ∈ L.U i := L.U_cover p.2
  obtain ⟨G,hG,_⟩ := GlueCharts.sections (V := fun p : OpenSlab a Y =>
    TangentSpace A₄ p →L[ℝ] TangentSpace A₄ p →L[ℝ] ℝ)
    (fun i => {p | p.2 ∈ L.U i}) hcov (Q.proposal ha α) (by
      intro i j p hi hj
      ext u v
      rw [Q.proposal_eq ha hT α i p hi,Q.proposal_eq ha hT α j p hj]
      exact he i j p hi hj _ _)
  exact ⟨G,hG⟩

theorem chart_maps (ha : 0 < a) (hT : 2*a < T) (α : A) (i : L.Patches) :
    MapsTo (Q.chart a ha α i) (Q.chart a ha α i).source (Einstein.Iteration.openSlab (2*T)) := by
  intro p _
  have ht := mem_time hT p.1
  exact Ioo_subset_Ioo (by linarith [Q.time.1] : -(2*T) ≤ -T)
    (by linarith [Q.time.1]) ht

theorem domain_label (ha : 0 < a) (hT : 2*a < T) (α : A) (i : L.Patches)
    (p : OpenSlab a Y) : p ∈ (Q.chart a ha α i).source ↔ p.2 ∈ L.U i := by
  rw [Q.chart_source ha hT]
  rfl

theorem proposal_entries (ha : 0 < a) (hT : 2*a < T) (α : A) (i : L.Patches) :
    ∀ p ∈ (Q.chart a ha α i).source, ∀ q, p ∈ (extChartAt A₄ q).source →
      HasSmoothEntriesAt A₄ (finBasis ℝ (ℝ × X)) (Q.proposal ha α i) q p :=
  GlueCharts.pullback_entries (Q.chart a ha α i).open_source
    (Einstein.Iteration.isOpen_openSlab _) (Q.chart_smooth ha α i)
    (Q.patch α i).form_setting.metric_on.smooth (Q.chart_maps ha hT α i)
    (fun _ _ _ _ => rfl)

theorem chart_bijective (ha : 0 < a) (α : A) (i : L.Patches) {p : OpenSlab a Y}
    (hp : p ∈ (Q.chart a ha α i).source) :
    Function.Bijective (mvfderiv A₄ (Q.chart a ha α i) p) := by
  let F := Q.chart a ha α i
  have hd := ((Q.chart_smooth ha α i).contMDiffAt (F.open_source.mem_nhds hp)).mdifferentiableAt
    (by simp)
  have hi := ((Q.chart_inverse_smooth ha α i).contMDiffAt
    (F.open_target.mem_nhds (F.map_source hp))).mdifferentiableAt (by simp)
  have he : F.symm ∘ F =ᶠ[𝓝 p] id :=
    (F.open_source.eventually_mem hp).mono fun _ hy => F.left_inv hy
  have hh := mfderiv_comp p hi hd
  rw [he.mfderiv_eq,mfderiv_id] at hh
  have hu : Function.Injective (mvfderiv A₄ F p) := by
    intro u v huv
    have H := congrArg (mfderiv D₄ A₄ F.symm (F p)) huv
    exact (DFunLike.congr_fun hh u).trans (H.trans (DFunLike.congr_fun hh v).symm)
  letI := tangent_finite A₄ p
  refine ⟨hu,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mvfderiv A₄ F p).toLinearMap) ?_).mp hu⟩
  rw [tangent_finrank,finrank_prod,finrank_self]
  simp [Einstein.X,Sobolev.Domain,Harmonic.X]

end PatchFamily
end Curvature.WaveAtlas
