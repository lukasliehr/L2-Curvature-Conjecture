import Curvature.Cartan.CurvatureSign.Local
import Curvature.Tensor.Derivative.Second

/-!
# Differentiating a vector inserted in a lower slot

For Definition 38.1 we use arbitrary smooth open representatives.
In the Hessian the vector inserted in the new slot of the inner
derivative contributes a connection correction of its own.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cap

open Chart Tensor

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {p : M}
    {g : BilinearField I M} {b : Basis ι ℝ E} {F : Ambient I M r (s+1)}
    {A : E → Entries ι r (s+1)} {Y : E → E} {G : E → Form E}
    {U D : Set E} {x : E}

def coord (b : Basis ι ℝ E) (v : E) (i : ι) := b.dualBasis i v

def inserted (b : Basis ι ℝ E) (Y : E → E) (A : E → Entries ι r (s+1)) (x : E) :=
  plug (coord b (Y x)) (A x)

theorem smooth_inserted (b : Basis ι ℝ E) (hY : ContDiffOn ℝ ∞ Y U) (hA : SmoothArray A U) :
    SmoothArray (inserted b Y A) U := by
  intro i j
  exact ContDiffOn.sum fun a _ =>
    ((b.dualBasis a).toContinuousLinearMap.contDiff.comp_contDiffOn hY).mul (hA i (Fin.cons a j))

theorem partials_inserted (b : Basis ι ℝ E) (hY : ContDiffOn ℝ ∞ Y U) (hA : SmoothArray A U)
    (hx : U ∈ 𝓝 x) (v : E) :
    partials (inserted b Y A) x v =
      plug (coord b (fderiv ℝ Y x v)) (A x) + plug (coord b (Y x)) (partials A x v) := by
  let c (t : ℝ) := x + t • v
  have hc : HasDerivAt c v 0 := by
    simpa [c] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have he : c 0 = x := by simp [c]
  have hy : DifferentiableAt ℝ Y (c 0) := by
    rw [he]; exact (hY.contDiffAt hx).differentiableAt (by simp)
  have hy' := hy.hasFDerivAt.comp_hasDerivAt 0 hc
  rw [he] at hy'
  have hv (i : ι) : HasDerivAt (fun t => coord b (Y (c t)) i)
      (coord b (fderiv ℝ Y x v) i) 0 :=
    (b.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hy'
  have ht := (curve_jet hA hx hc he).plug (y := fun t => coord b (Y (c t)))
    (congrArg (fun z => coord b (Y z)) he) hv
  exact ((curve_jet (smooth_inserted b hY hA) hx hc he).unique ht (.of_forall fun _ => rfl)).2

theorem corrected_inserted (b : Basis ι ℝ E) (G : E → Form E) (hY : ContDiffOn ℝ ∞ Y U)
    (hA : SmoothArray A U) (hx : U ∈ 𝓝 x) (v : E) :
    corrected b G (inserted b Y A) x v =
      plug (coord b (fderiv ℝ Y x v + christoffel G x v (Y x))) (A x) +
        plug (coord b (Y x)) (corrected b G A x v) := by
  have hv : coord b (fderiv ℝ Y x v + christoffel G x v (Y x)) =
      coord b (fderiv ℝ Y x v) + (frameMatrix b (christoffel G x v)).mulVec (coord b (Y x)) := by
    funext k
    simp only [coord,map_add,Pi.add_apply,Matrix.mulVec,dotProduct,frameMatrix_apply]
    exact congrArg (_ + ·)
      (evaluation_sum b ((b.dualBasis k).comp (christoffel G x v).toLinearMap) (Y x)).symm
  rw [corrected,partials_inserted b hY hA hx,inserted,covar_plug,hv]
  rfl

variable (ha : HasChartExtensions I I (id : M → M)) {X : ∀ q : M, TangentSpace I q}

def along (g : BilinearField I M) (b : Basis ι ℝ E) (X : ∀ q : M, TangentSpace I q)
    (F : Ambient I M r s) : Ambient I M r s :=
  fun q => insert 0 (X q) (localDerivative ha g b F q)

namespace Rep

variable (R : Rep (preferred ha p) g b F p) (hY : VectorRepresentative I X p p Y D)

include hY in
def localInsert : Rep (preferred ha p) g b (fun q => insert 0 (X q) (F q)) p := by
  let A := preferred ha p
  refine ⟨R.source,R.domain ∩ D,⟨R.mem,hY.mem⟩,R.metric,inserted b Y R.tensor,
    R.regular.mono (R.regular.isOpen.inter hY.isOpen) inter_subset_left,
    smooth_inserted b (hY.smooth.mono inter_subset_right)
      (fun i j => (R.smooth i j).mono inter_subset_left),
    fun _ hz => R.metric_agrees ⟨hz.1,hz.2.1⟩,?_⟩
  intro z hz
  obtain ⟨q,hq,rfl⟩ := (A.chart.extend I).surjOn hz.1
  have hv : q ∈ A.chart.source := by rwa [A.chart.extend_source] at hq
  have he : Y (A.chart.extend I q) = A.D q (X q) := hY.eval hq hz.2.2
  rw [inserted,he,R.agrees ⟨hz.1,hz.2.1⟩]
  ext i j
  dsimp only [A] at hv ⊢
  simp only [plug,Matrix.of_apply,entries_apply b _ (preferred ha p) ha hv,insert_first,
    SmoothChart.dual_apply,coord]
  rfl

end Rep
end Curvature.Cap
