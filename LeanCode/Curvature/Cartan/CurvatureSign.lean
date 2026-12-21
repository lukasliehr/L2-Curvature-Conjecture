import Curvature.Cartan.CurvatureSign.Hessian
import Curvature.Cartan.CurvatureSign.Raising
import Curvature.Tensor.WeightedContractions.Trace

/-!
# Curvature convention, wave and commutator

Definition 38.1 (`st:curvature-sign:conventions`). The smoothness
hypotheses are imposed only at points in the relative open set. All
the slots of each derivative live in the full ambient fibre. The
direction of the outer differentiation is first.
-/

open Filter Module Set IsManifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan
open Tensor Tensor.WeightedContractions Cap Chart

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {p : M}
    {g : BilinearField I M} {b : Basis ι ℝ E} {F : Ambient I M r s} {O : Set M}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)

/-- Smoothness witnessed by ambient extensions of every component. -/
def TensorSmoothOn (I : ModelWithCorners ℝ E H) (b : Basis ι ℝ E)
    (F : Ambient I M r s) (O : Set M) :=
  ∀ p ∈ O, ∀ a, p ∈ (extChartAt I a).source → ∀ i j,
    Coarea.ExtendsAt ∞ (extChartAt I a).target (extChartAt I a p) (Coarea.tensorEntry I b F a i j)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem tensorSmoothOn_of_global (h : Coarea.RegularTensor I b ∞ F) (O : Set M) :
    TensorSmoothOn I b F O := fun _ _ a hp => h a _ ((extChartAt I a).map_source hp)

include hg in
theorem TensorSmoothOn.rep (h : TensorSmoothOn I b F O) (hp : p ∈ O) (a : M)
    (hs : p ∈ (extChartAt I a).source) : Nonempty (Rep (preferred ha a) g b F p) := by
  obtain ⟨G,W,hG⟩ := hg.local_extension p a hs
  have hc := h p hp a hs
  unfold Coarea.ExtendsAt at hc
  choose Y V ho hy hY he using hc
  let U := ⋂ i, ⋂ j, V i j
  have hu (i j) : U ⊆ V i j := fun _ h => mem_iInter.mp (mem_iInter.mp h i) j
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (ho i)
  have hx : extChartAt I a p ∈ U := mem_iInter.mpr fun i => mem_iInter.mpr (hy i)
  refine ⟨⟨by rwa [extChartAt_source] at hs,W ∩ U,⟨hG.mem,hx⟩,G,
    fun x => Matrix.of fun i j => Y i j x,
    hG.metric.mono (hG.metric.isOpen.inter hU) inter_subset_left,
    fun i j => (hY i j).mono (fun _ hz => hu i j hz.2),
    fun _ hz => hG.agrees ⟨hz.1,hz.2.1⟩,?_⟩⟩
  exact fun _ hz => Matrix.ext fun i j => he i j ⟨hz.1,hu i j hz.2.2⟩

include hg in
theorem TensorSmoothOn.derivative (h : TensorSmoothOn I b F O) :
    TensorSmoothOn I b (localDerivative ha g b F) O := by
  intro p hp a hs i j
  let R := (h.rep ha hg hp a hs).some.localAdvance ha
  exact ⟨fun y => R.tensor y i j,R.domain,R.regular.isOpen,R.mem,R.smooth i j,
    fun y hy => congrArg (fun T => T i j) (R.agrees hy)⟩

include ha in
theorem curvature_smooth (b : Basis ι ℝ E) (O : Set M) (k : ℕ) :
    TensorSmoothOn I b (hg.jetTensor k) O :=
  tensorSmoothOn_of_global (hg.regular_jetTensor ha b k) _

/-- Only the points inside the frame domain must carry a basis. -/
structure Frame (I : ModelWithCorners ℝ E H) (O : Set M) where
  vector : Slot → ∀ p : M, TangentSpace I p
  smooth : ∀ a, VectorSmoothOn I (vector a) O
  basis : ∀ p ∈ O, Basis Slot ℝ (TangentSpace I p)
  basis_eq : ∀ p (hp : p ∈ O) a, basis p hp a = vector a p

include ha in
theorem Frame.curvature (e : Frame I O) (ho : IsOpen O) (hp : p ∈ O) (a b c d : Slot) :
    Bel.entries (e.basis p hp) (hg.jetTensor 0 p) a b c d =
      g p (cov hg (e.vector a) (cov hg (e.vector b) (e.vector d)) p -
        cov hg (e.vector b) (cov hg (e.vector a) (e.vector d)) p -
        cov hg (mlieBracket I (e.vector a) (e.vector b)) (e.vector d) p) (e.vector c p) := by
  rw [curvature_entry,hg.lower_mixed,← mixed_commutator ha hg ho hp
    (e.smooth a) (e.smooth b) (e.smooth d)]
  simp only [e.basis_eq]

variable {U : Ambient I M 0 s}

def wave (b : Basis ι ℝ E) (U : Ambient I M 0 s) : Ambient I M 0 s := fun p =>
  tracePair (hg.flat p) (localDerivative ha g b (localDerivative ha g b U) p)

def commutator (g : BilinearField I M) (b : Basis ι ℝ E) (U : Ambient I M 0 s)
    (p : M) (x y : TangentSpace I p) : Tensor (TangentSpace I p) 0 s :=
  let T := localDerivative ha g b (localDerivative ha g b U) p
  insert 0 y (insert 0 x T) - insert 0 x (insert 0 y T)

theorem wave_entry (b : Basis ι ℝ E) (U : Ambient I M 0 s)
    (e : Basis Slot ℝ (TangentSpace I p)) (J : Fin s → Slot) :
    components e 0 s (wave ha hg b U p) (Fin.elim0,J) =
      ∑ i, ∑ j, (gram g e)⁻¹ i j * components e 0 _
        (localDerivative ha g b (localDerivative ha g b U) p)
          (Fin.elim0,Fin.cons i (Fin.cons j J)) :=
  tracePair_components (hg.flat p) e (hg.symm p) _ _

theorem raised_derivative (b : Basis ι ℝ E) (U : Ambient I M 0 s)
    (e : Basis Slot ℝ (TangentSpace I p)) (J : Fin s → Slot) (a : Slot) :
    components e 1 s ((lower (hg.flat p) 0 0).symm (localDerivative ha g b U p)) (![a],J) =
      ∑ i, (gram g e)⁻¹ a i *
        components e 0 _ (localDerivative ha g b U p) (Fin.elim0,Fin.cons i J) := by
  have he := raise_components e (hg.flat p) (hg.symm p) (0 : Fin 1) (0 : Fin (s+1))
    (localDerivative ha g b U p) Fin.elim0 J a
  rw [show Fin.insertNth (α := fun _ => Slot) (0 : Fin 1) a Fin.elim0 = ![a] by
    funext k; fin_cases k; rfl] at he
  simp only [Fin.insertNth_zero'] at he
  exact he

include hg in
theorem Frame.commutator (e : Frame I O) (hp : p ∈ O) (hU : TensorSmoothOn I b U O)
    (a c : Slot) :
    Cartan.commutator ha g b U p (e.basis p hp a) (e.basis p hp c) =
      along ha g b (e.vector a) (along ha g b (e.vector c) U) p -
      along ha g b (e.vector c) (along ha g b (e.vector a) U) p -
      along ha g b (mlieBracket I (e.vector a) (e.vector c)) U p := by
  rw [e.basis_eq,e.basis_eq]
  exact hessian_commutator ha hg (hU.rep ha hg hp p (mem_extChartAt_source p)).some hp
    (e.smooth a) (e.smooth c)

end Curvature.Cartan
