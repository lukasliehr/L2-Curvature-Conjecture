import Curvature.WaveAtlas.GlueCharts.Cover

/-!
# Gluing tensor components of any order and type

For `st:fm203-1:glue-charts`, prescribe regular arrays in the
original charts. Each overlap uses the full derivative of the
forward and reverse transition representatives. The physical tensor
is reconstructed in the preferred frame at each point. Compatibility
gives its entries in every other generating chart.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.WaveAtlas.GlueCharts.Generators

open Cap (Change SmoothChart Ambient entries)
open Tensor (Entries frameMatrix components)

variable {E H S ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace S] {I : ModelWithCorners ℝ E H}
    [Fintype κ] [DecidableEq κ] (A : Generators I S ι)
    (b : Basis κ ℝ E) {r s : ℕ} (X : ι → E → Entries κ r s) {k : ℕ∞ω}

def Regular (k : ℕ∞ω) : Prop :=
  ∀ i y, y ∈ ((A.chart i).extend I).target → ∀ u v,
    Coarea.ExtendsAt k ((A.chart i).extend I).target y (fun z => X i z u v)

def Consistent : Prop :=
  ∀ i j p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
    ∃ (R : Change I (A.chart i) (A.chart j) p) (T : Change I (A.chart j) (A.chart i) p),
      X j ((A.chart j).extend I p) =
        Tensor.act (frameMatrix b (fderiv ℝ R.f ((A.chart i).extend I p)))
          (frameMatrix b (fderiv ℝ T.f ((A.chart j).extend I p))) (X i ((A.chart i).extend I p))

def chartData (i : ι) : letI := A.charted
    SmoothChart I S := A.smoothChart (A.basic i)

def Represents :
    letI := A.charted
    Ambient I S r s → Prop := by
  letI := A.charted
  exact fun F => ∀ i p, p ∈ (A.chart i).source →
    entries b F (A.chartData i) ((A.chart i).extend I p) = X i ((A.chart i).extend I p)

variable [FiniteDimensional ℝ E]

def tensor : letI := A.charted
    Ambient I S r s := by
  letI := A.charted
  letI := A.manifold
  exact fun p => (components ((A.chartData (A.index p)).basis A.extensions (A.mem p) b) r s).symm
    (fun ij => X (A.index p) ((A.chart (A.index p)).extend I p) ij.1 ij.2)

theorem at_center (p : S) :
    letI := A.charted
    entries b (A.tensor b X) (A.chartData (A.index p)) ((A.chart (A.index p)).extend I p) =
      X (A.index p) ((A.chart (A.index p)).extend I p) := by
  letI := A.charted
  letI := A.manifold
  ext i j
  refine (Cap.entries_apply b _ (A.chartData (A.index p)) A.extensions (A.mem p) i j).trans ?_
  rw [tensor,LinearEquiv.apply_symm_apply]

theorem represents (h : A.Consistent b X) : A.Represents b X (A.tensor b X) := by
  letI := A.charted
  letI := A.manifold
  intro i p hp
  obtain ⟨R,T,he⟩ := h (A.index p) i p (A.mem p) hp
  refine (Cap.entries_change b (A.tensor b X) (A.chartData (A.index p)) (A.chartData i)
    A.extensions R T (A.mem p) hp R.mem T.mem).trans ?_
  exact (congrArg (Tensor.act (frameMatrix b (fderiv ℝ R.f ((A.chart (A.index p)).extend I p)))
    (frameMatrix b (fderiv ℝ T.f ((A.chart i).extend I p)))) (A.at_center b X p)).trans he.symm

omit [FiniteDimensional ℝ E] in
theorem regular (h : A.Regular X k) :
    letI := A.charted
    ∀ F : Ambient I S r s, A.Represents b X F → Coarea.RegularTensor I b k F := by
  letI := A.charted
  intro F hF a y hy i j
  obtain ⟨f,U,ho,hu,hf,he⟩ := h (A.index a) y hy i j
  refine ⟨f,U,ho,hu,hf,fun z hz => (he hz).trans ?_⟩
  obtain ⟨p,hp,rfl⟩ := (extChartAt I a).surjOn hz.1
  rw [extChartAt_source] at hp
  exact congrArg (fun m => m i j) (hF (A.index a) p hp).symm

theorem unique :
    letI := A.charted
    ∀ F G : Ambient I S r s, A.Represents b X F → A.Represents b X G → F = G := by
  letI := A.charted
  letI := A.manifold
  intro F G hF hG
  funext p
  let C := A.chartData (A.index p)
  apply (components (C.basis A.extensions (A.mem p) b) r s).injective
  funext ⟨i,j⟩
  rw [← Cap.entries_apply b F C A.extensions (A.mem p),
    ← Cap.entries_apply b G C A.extensions (A.mem p)]
  exact congrArg (fun m => m i j) ((hF _ _ (A.mem p)).trans (hG _ _ (A.mem p)).symm)

theorem glue (h : A.Regular X k) (hc : A.Consistent b X) :
    letI := A.charted
    ∃! F : Ambient I S r s, Coarea.RegularTensor I b k F ∧ A.Represents b X F := by
  letI := A.charted
  have he := A.represents b X hc
  exact ⟨A.tensor b X,⟨A.regular b X h _ he,he⟩,fun F hF => A.unique b X _ _ hF.2 he⟩

end Curvature.WaveAtlas.GlueCharts.Generators
