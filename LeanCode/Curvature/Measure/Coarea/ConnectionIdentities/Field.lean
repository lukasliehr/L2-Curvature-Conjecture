import Curvature.Measure.Coarea.ConnectionIdentities.Moving

/-!
# First derivatives of C¹ sections at a face

For st:coarea:connection-identities, use within derivatives for each
component in the preferred chart. Open representatives are only used
to compute them. At smooth inputs this gives the first mixed ambient jet.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.Connection
open Tensor Chart Cap

variable {E M H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {a p : M}
    {F G : Ambient I M r s} {b : Basis ι ℝ E}
    {A B : E → Entries ι r s}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)

abbrev frame (a : M) (hp : p ∈ (chartAt H a).source) (b : Basis ι ℝ E) :=
  (Cap.preferred ha a).basis ha hp b

def Represents (ha : HasChartExtensions I I (id : M → M))
    (b : Basis ι ℝ E) (F : Ambient I M r s) (a p : M) (A : E → Entries ι r s) : Prop :=
  Diff A (extChartAt I a p) ∧ A =ᶠ[𝓝[(extChartAt I a).target] (extChartAt I a p)]
    entries b F (Cap.preferred ha a)

omit [FiniteDimensional ℝ E] in
theorem represents (hF : RegularTensor I b 1 F) (hp : p ∈ (extChartAt I a).source) :
    ∃ A, Represents ha b F a p A := by
  have hc := hF a (extChartAt I a p) ((extChartAt I a).map_source hp)
  unfold ExtendsAt at hc
  choose Y V ho hy hs he using hc
  refine ⟨fun x => Matrix.of fun i j => Y i j x, fun i j =>
    ((hs i j).contDiffAt ((ho i j).mem_nhds (hy i j))).differentiableAt one_ne_zero, ?_⟩
  have hn : (⋂ i, ⋂ j, V i j) ∈ 𝓝 (extChartAt I a p) :=
    (isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (ho i))).mem_nhds
      (mem_iInter.mpr fun i => mem_iInter.mpr (hy i))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with y ht hv
  exact Matrix.ext fun i j => he i j ⟨ht,mem_iInter.mp (mem_iInter.mp hv i) j⟩

theorem values (h : Represents ha b F a p A) (hp : p ∈ (chartAt H a).source)
    (i : Fin r → ι) (j : Fin s → ι) :
    A (extChartAt I a p) i j = components (frame ha a hp b) r s (F p) (i,j) := by
  have hx : extChartAt I a p ∈ (extChartAt I a).target :=
    (extChartAt I a).map_source (by rwa [extChartAt_source])
  rw [h.2.eq_of_nhdsWithin hx]
  exact entries_apply b F _ ha hp _ _

/-- All rank and variance choices use the same chart and the same metric. -/
def cov (b : Basis ι ℝ E) (F : Ambient I M r s) (p : M) (v : TangentSpace I p) :
    Tensor (TangentSpace I p) r s :=
  let x := extChartAt I p p
  let d := chartD I p p v
  let T := entries b F (Cap.preferred ha p)
  let D := Matrix.of fun i j => fderivWithin ℝ (fun y => T y i j) (extChartAt I p).target x d
  let C := covar (frameMatrix b (christoffel (hg.representative p) x d)) (T x) D
  (components (frame ha p (mem_chart_source H p) b) r s).symm fun ij => C ij.1 ij.2

theorem cov_components (h : Represents ha b F p p A) (v : TangentSpace I p)
    (i : Fin r → ι) (j : Fin s → ι) :
    components (frame ha p (mem_chart_source H p) b) r s (cov ha hg b F p v) (i,j) =
      corrected b (hg.representative p) A (extChartAt I p p) (chartD I p p v) i j := by
  let T := entries b F (Cap.preferred ha p)
  let x := extChartAt I p p
  have hm := mem_extChartAt_target (I := I) p
  have he : T x = A x := (h.2.eq_of_nhdsWithin hm).symm
  have hd : (Matrix.of fun k l => fderivWithin ℝ (fun y => T y k l) (extChartAt I p).target x
      (chartD I p p v)) = partials A x (chartD I p p v) := by
    ext k l
    have H : (fun y => T y k l) =ᶠ[𝓝[(extChartAt I p).target] x] fun y => A y k l :=
      h.2.symm.mono fun _ hy => congrArg (fun M => M k l) hy
    exact DFunLike.congr_fun ((H.fderivWithin_eq (H.eq_of_nhdsWithin hm)).trans
      ((h.1 k l).fderivWithin (uniqueDiffOn_extChartAt_target _ _ hm))) _
  rw [cov, LinearEquiv.apply_symm_apply]
  unfold corrected
  exact congrArg₂ (fun W D => covar (frameMatrix b (christoffel (hg.representative p) x
    (chartD I p p v))) W D i j) he hd

theorem cov_smooth (hF : RegularTensor I b ∞ F) (p : M) (v : TangentSpace I p) :
    cov ha hg b F p v = Tensor.insert 0 v (Cap.derivative ha hg hF p) := by
  let R := chosen ha hg hF p
  let x := extChartAt I p p
  have h : Represents ha b F p p R.tensor := by
    refine ⟨fun i j => ((R.smooth i j).contDiffAt
      (R.regular.isOpen.mem_nhds R.mem)).differentiableAt (by simp),?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (R.regular.isOpen.mem_nhds R.mem)] with y hy hu
    exact R.agrees ⟨hy,hu⟩
  obtain ⟨U,P⟩ := hg.representative_spec p
  have hc : christoffel (hg.representative p) x = christoffel R.metric x := by
    exact P.metric.christoffel_eqOn R.regular
      ((uniqueDiffOn_extChartAt_target p).inter (P.metric.isOpen.inter R.regular.isOpen))
      (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)
      (fun _ hx => (P.agrees ⟨hx.1,hx.2.1⟩).trans (R.metric_agrees ⟨hx.1,hx.2.2⟩).symm)
      ⟨mem_extChartAt_target p,P.mem,R.mem⟩
  apply (components (frame ha p (mem_chart_source H p) b) r s).injective
  funext ij
  obtain ⟨i,j⟩ := ij
  rw [cov_components ha hg h v]
  unfold corrected
  rw [hc]
  exact (R.insert_value ha v i j).symm

end Curvature.Coarea.Connection
