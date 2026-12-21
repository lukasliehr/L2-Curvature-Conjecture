import Curvature.Bel.VacuumCurrent.Basic

/-!
# A smooth covector representative

Lemma 19.47 (`st:fd021-1:vacuum-current`). On an open representative
of the metric use the Maxwell expression, which is an ordinary
polynomial in the metric, inverse and curvature components. The
identity with the Bel–Robinson tensor is needed only on the vacuum side.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Region

namespace Current
open VacuumDivergence

abbrev Metric := ChartPoint → Chart.Form ChartPoint

def curvatureArray (e : Basis Slot ℝ ChartPoint) (G : Metric) (p : ChartPoint) : Components :=
  fun i j k l => Chart.curvatureValue G p (e i) (e j) (e k) (e l)

def curvatureTensor (G : Metric) (p : ChartPoint) : Tensor ChartPoint 0 4 :=
  (Tensor.covariantEquiv _ 4).symm (Chart.curvature G p).toMultilinearMap

theorem curvature_entries (e : Basis Slot ℝ ChartPoint) (G : Metric) (p : ChartPoint) :
    entries e (curvatureTensor G p) = curvatureArray e G p := by
  funext i j k l
  rw [entries_apply,value,curvatureTensor,LinearEquiv.apply_symm_apply]
  rfl

def array (e : Basis Slot ℝ ChartPoint) (G : Metric) (p : ChartPoint) : Components :=
  expression (Chart.gram (G p) e) (Chart.gram (G p) e)⁻¹
    (curvatureArray e G p) (curvatureArray e G p)

def triple (F : Components) (x : Slot → ℝ) (i : Slot) : ℝ :=
  ∑ j, ∑ k, ∑ l, F i j k l * x j * x k * x l

def covector (e : Basis Slot ℝ ChartPoint) (G : Metric) (Y : ChartPoint → ChartPoint)
    (p : ChartPoint) : ChartPoint →L[ℝ] ℝ :=
  ∑ i, triple (array e G p) (e.repr (Y p)) i • (e.coord i).toContinuousLinearMap

theorem triple_apply (e : Basis Slot ℝ ChartPoint) (A : Tensor ChartPoint 0 4)
    (Y : ChartPoint) (i : Slot) :
    triple (entries e A) (e.repr Y) i = value A (e i) Y Y Y := by
  have he := Observer.expand (Tensor.covariantEquiv ChartPoint 4 A) e ![e i,Y,Y,Y]
  rw [value,he]
  simp only [DivCurl.sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
  have ha (a b c d : Slot) :
      Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.elim0 : Fin 0 → Slot)))) =
        ![a,b,c,d] := by funext l; fin_cases l <;> rfl
  have hb (a b c d : Slot) :
      (fun r : Slot => e (![a,b,c,d] r)) = ![e a,e b,e c,e d] := by
    funext l; fin_cases l <;> rfl
  simp only [ha,hb,Fin.prod_univ_four]
  simp [triple,entries_apply,value,Finsupp.single_apply,ite_mul,mul_ite,
    Finset.sum_ite_irrel,mul_assoc]

theorem covector_apply (e : Basis Slot ℝ ChartPoint) (G : Metric)
    (Y : ChartPoint → ChartPoint) (p : ChartPoint) (i : Slot) :
    covector e G Y p (e i) = triple (array e G p) (e.repr (Y p)) i := by
  simp [covector,sum_apply,smul_apply,smul_eq_mul,Finsupp.single_apply]

theorem covector_eq (e : Basis Slot ℝ ChartPoint) (G : Metric) (Y : ChartPoint → ChartPoint)
    (p : ChartPoint) (A : Tensor ChartPoint 0 4) (ha : entries e A = array e G p)
    (X : ChartPoint) : covector e G Y p X = value A X (Y p) (Y p) (Y p) := by
  have he : (covector e G Y p).toLinearMap = (firstPair A (Y p) (Y p)).flip (Y p) := by
    apply e.ext
    intro i
    change covector e G Y p (e i) = _
    rw [covector_apply,← ha,triple_apply]
    rfl
  exact DFunLike.congr_fun he X

variable {G : Metric} {U : Set ChartPoint}

theorem array_eq (e : Basis Slot ℝ ChartPoint) {p : ChartPoint}
    (hG : Chart.IsMetricOn G U) (hp : p ∈ U) (L : ChartPoint ≃ₗ[ℝ] Dual ℝ ChartPoint)
    (he : ∀ X Y, L X Y = G p X Y) :
    entries e (bilinear L (curvatureTensor G p) (curvatureTensor G p)) = array e G p := by
  have hs (X Y) : L X Y = L Y X := by rw [he,he,hG.symm _ hp]
  have hm : (Matrix.of fun i j => L (e i) (e j)) = Chart.gram (G p) e := by
    ext i j; rw [Matrix.of_apply,he,Chart.gram_apply]
  rw [entries_bilinear e hs,hm,curvature_entries]
  rfl

theorem array_smooth (e : Basis Slot ℝ ChartPoint) (hG : Chart.IsMetricOn G U)
    (i j k l : Slot) : ContDiffOn ℝ ∞ (fun p => array e G p i j k l) U := by
  have hc (i j k l) : ContDiffOn ℝ ∞ (fun p => curvatureArray e G p i j k l) U :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => ChartPoint) ℝ
      ![e i,e j,e k,e l]).contDiff.comp_contDiffOn hG.smooth_curvature
  exact smooth_expression (g := fun p => Chart.gram (G p) e)
    (H := fun p => (Chart.gram (G p) e)⁻¹)
    (fun _ _ => (hG.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
    (hG.smooth_inverse_entry e) hc hc i j k l

theorem covector_smooth (e : Basis Slot ℝ ChartPoint) (hG : Chart.IsMetricOn G U)
    {Y : ChartPoint → ChartPoint} (hY : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (covector e G Y) U := by
  have hc (i) : ContDiffOn ℝ ∞ (fun p => e.repr (Y p) i) U :=
    (e.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn hY
  have ht (i) : ContDiffOn ℝ ∞ (fun x => triple (array e G x) (e.repr (Y x)) i) U :=
    ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      (((array_smooth e hG i j k l).mul (hc j)).mul (hc k)).mul (hc l)
  exact ContDiffOn.sum fun i _ => (ht i).smul (contDiffOn_const (c := (e.coord i).toContinuousLinearMap))

end Current

open Current VacuumDivergence
variable (R : Region) {p : ChartPoint}

theorem curvature_regular (i j k l : Slot) :
    ChartSmooth R.O (fun p => entries basis (R.curvature p) i j k l) := by
  intro p hp
  obtain ⟨U,G,hu,hg,he,_⟩ := R.metric p hp
  refine ⟨fun x => curvatureArray basis G x i j k l,U,hg.isOpen,hu,?_,?_⟩
  · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => ChartPoint) ℝ
      ![basis i,basis j,basis k,basis l]).contDiff.comp_contDiffOn hg.smooth_curvature
  · intro x hx
    dsimp only
    rw [entries_apply,value,R.curvature_eq hx.1 hg hx.2 he]
    rfl

theorem bel_array (hp : p ∈ R.O) {U : Set ChartPoint} {G : Metric}
    (hg : Chart.IsMetricOn G U) (hu : p ∈ U) (he : EqOn G R.g (R.O ∩ U))
    (e : Basis Slot ℝ ChartPoint) : entries e (R.bel p) = array e G p := by
  obtain ⟨_,hb,_,_⟩ := R.adapted hp
  have hr : R.curvature p = curvatureTensor G p :=
    (Tensor.covariantEquiv _ 4).injective (by
      rw [R.curvature_eq hp hg hu he,curvatureTensor,LinearEquiv.apply_symm_apply])
  rw [R.bel_eq hp,Q_eq_bilinear (R.curvature_weyl hp) hb,hr]
  exact array_eq e hg hu _ (fun X Y => by rw [R.flat_apply,he ⟨hp,hu⟩])

theorem P_eq (hp : p ∈ R.O) {U : Set ChartPoint} {G : Metric}
    (hg : Chart.IsMetricOn G U) (hu : p ∈ U) (he : EqOn G R.g (R.O ∩ U))
    (e : Basis Slot ℝ ChartPoint) {Y : ChartPoint → ChartPoint} (hy : Y p = R.T p) :
    covector e G Y p = R.P p := by
  apply ContinuousLinearMap.ext
  intro X
  rw [covector_eq e G Y p _ (R.bel_array hp hg hu he e),hy,R.P_apply]

theorem smooth_P : ChartSmooth R.O R.P := by
  intro p hp
  obtain ⟨U,G,hu,hg,he,_⟩ := R.metric p hp
  obtain ⟨Y,V,ho,hv,hy,hy'⟩ := R.smoothT p hp
  refine ⟨covector basis G Y,U ∩ V,hg.isOpen.inter ho,⟨hu,hv⟩,
    covector_smooth basis (hg.mono (hg.isOpen.inter ho) inter_subset_left) (hy.mono inter_subset_right),
    fun _ hx => R.P_eq hx.1 hg hx.2.1 he _ (hy' ⟨hx.1,hx.2.2⟩)⟩

end Curvature.Bel.Region
