import Curvature.Cartan.CurvatureSign
import Curvature.Cartan.Ricci.Partials

/-!
# Ricci identity in an arbitrary frame at a boundary point

Lemma 38.2 (`st:curvature-sign:ricci`). The covariant action carries
a minus sign. Replacing the endomorphism by the fourth-slot raising
absorbs precisely that sign, leaving the sum over ordered slots.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan
open Chart Tensor Cap

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [Fintype ι] [DecidableEq ι] {s : ℕ} {p : M}
    {g : BilinearField I M} {b : Basis ι ℝ E} {F : Ambient I M 0 s} {O : Set M}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)

def endomorphism (p : M) (X Y : TangentSpace I p) : Module.End ℝ (TangentSpace I p) where
  toFun := hg.mixed p X Y
  map_add' u v := by simp only [SmoothMetric.mixed,map_add]
  map_smul' t v := by simp only [SmoothMetric.mixed,map_smul,RingHom.id_apply]

theorem matrix_endomorphism (R : Rep (preferred ha p) g b F p) (x y : TangentSpace I p) :
    let A := preferred ha p
    let B := A.basis ha R.source b
    LinearMap.toMatrix B B (endomorphism hg p x y) =
      frameMatrix b (curvatureOp (christoffel R.metric) (extChartAt I p p)
        (chartD I p p x) (chartD I p p y)) := by
  have P : MetricRepresentative I g p p R.metric R.domain :=
    ⟨mem_extChartAt_source _,R.mem,R.regular,R.metric_agrees⟩
  let A := preferred ha p
  let B := A.basis ha R.source b
  ext i j
  rw [LinearMap.toMatrix_apply]
  change B.repr (hg.mixed p x y (B j)) i = _
  rw [← Basis.dualBasis_apply,SmoothChart.dual_apply,frameMatrix_apply]
  change b.dualBasis i (chartD I p p (hg.mixed p x y (B j))) = _
  rw [hg.mixed_eq ha P]
  exact congrArg (fun z => b.dualBasis i (curvatureOp (christoffel R.metric)
    (extChartAt I p p) (chartD I p p x) (chartD I p p y) z)) (A.D_basis ha R.source b j)

theorem exchange (R : Rep (preferred ha p) g b F p) (x y : TangentSpace I p)
    (e : Basis Slot ℝ (TangentSpace I p)) :
    componentArray e (commutator ha g b F p x y) =
      curvatureAction (LinearMap.toMatrix e e (endomorphism hg p x y)) (componentArray e (F p)) := by
  let A := preferred ha p
  let B := A.basis ha R.source b
  let T := R.localAdvance ha
  have he (u : TangentSpace I p) :
      componentArray B (insert 0 u (localDerivative ha g b (localDerivative ha g b F) p)) =
        corrected b R.metric (advance b R.metric R.tensor) (extChartAt I p p) (chartD I p p u) := by
    ext i j
    rw [componentArray,Matrix.of_apply,T.localDerivative_eq ha,T.insert_value]
    rfl
  have hw : componentArray B (F p) = R.tensor (extChartAt I p p) := by
    ext i j
    change _ = R.tensor (A.chart.extend I p) i j
    rw [R.at_center,entries_apply b _ _ ha R.source]
    rfl
  apply curvatureAction_transfer B e
  have hm : LinearMap.toMatrix B B (endomorphism hg p x y) = _ := matrix_endomorphism ha hg R x y
  rw [commutator,componentArray_sub,hm,hw]
  rw [show B = A.basis ha R.source b from rfl,plug_insert ha R.source b y,
    plug_insert ha R.source b x (insert 0 y _)]
  rw [show componentArray (A.basis ha R.source b) (insert 0 x _) = _ from he x,
    show componentArray (A.basis ha R.source b) (insert 0 y _) = _ from he y]
  exact Cap.exchange b R.regular R.mem R.smooth _ _

theorem ricci (hF : TensorSmoothOn I b F O) (hp : p ∈ O) (e : Basis Slot ℝ (TangentSpace I p))
    (a c : Slot) (J : Fin s → Slot) :
    components e 0 s (commutator ha g b F p (e a) (e c)) (Fin.elim0,J) =
      ∑ j, ∑ k, literal hg e a c (J j) k *
        components e 0 s (F p) (Fin.elim0,Function.update J j k) := by
  let R := (hF.rep ha hg hp p (mem_extChartAt_source p)).some
  have hh := congrArg (fun T => T Fin.elim0 J) (exchange ha hg R (e a) (e c) e)
  rw [curvatureAction_apply] at hh
  have he (i j : Slot) :
      LinearMap.toMatrix e e (endomorphism hg p (e a) (e c)) i j = -literal hg e a c j i := by
    rw [LinearMap.toMatrix_apply,← Basis.dualBasis_apply]
    exact (omega_mixed hg e a c i j).symm.trans (omega_sign hg e a c i j)
  simpa only [Finset.univ_eq_empty,Finset.sum_empty,zero_sub,he,neg_mul,
    Finset.sum_neg_distrib,neg_zero,neg_neg,componentArray,Matrix.of_apply] using! hh

theorem ricci_jet (b : Basis ι ℝ E) (m : ℕ) (e : Basis Slot ℝ (TangentSpace I p))
    (a c : Slot) (J : Fin (4+m) → Slot) :
    components e 0 _ (commutator ha g b (hg.jetTensor m) p (e a) (e c)) (Fin.elim0,J) =
      ∑ j, ∑ k, literal hg e a c (J j) k *
        components e 0 _ (hg.jetTensor m p) (Fin.elim0,Function.update J j k) :=
  ricci ha hg (curvature_smooth ha hg b univ m) (mem_univ _) e a c J

include hg in
theorem ricci_scalar {f : Ambient I M 0 0} (hf : TensorSmoothOn I b f O)
    (hp : p ∈ O) (e : Basis Slot ℝ (TangentSpace I p)) (a c : Slot) :
    commutator ha g b f p (e a) (e c) = 0 := by
  apply (components e 0 0).injective
  funext ⟨i,j⟩
  rw [show i = Fin.elim0 from Subsingleton.elim _ _,ricci ha hg hf hp,map_zero]
  simp

theorem ricci_covector {u : Ambient I M 0 1} (hu : TensorSmoothOn I b u O)
    (hp : p ∈ O) (e : Basis Slot ℝ (TangentSpace I p)) (a c d : Slot) :
    let v := fun j => components e 0 1 (u p) (Fin.elim0,![j])
    components e 0 1 (commutator ha g b u p (e a) (e c)) (Fin.elim0,![d]) =
      -(∑ j, omega hg e a c j d * v j) ∧
    -(∑ j, omega hg e a c j d * v j) = ∑ j, literal hg e a c d j * v j := by
  have he (j : Slot) : Function.update (![d] : Fin 1 → Slot) 0 j = ![j] := by
    funext l; fin_cases l; simp
  simp only [ricci ha hg hu hp,Fin.sum_univ_one,he,omega_sign,neg_mul,
    Finset.sum_neg_distrib,neg_neg]
  exact ⟨rfl,trivial⟩

end Curvature.Cartan
