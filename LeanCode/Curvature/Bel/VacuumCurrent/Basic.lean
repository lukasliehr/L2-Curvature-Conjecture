import Curvature.Bel.Region.Current
import Curvature.Bel.Region.Flat
import Curvature.Bel.VacuumDivergence
import Curvature.Bel.Algebra

/-!
# Curvature and the current in a relative comparison chart

For `st:fd021-1:vacuum-current`, the curvature uses the whole ambient
jet of any metric representative. Values outside the specified chart
are immaterial. The current is a covector on the product vector space.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Region

variable (R : Region) {p : ChartPoint}

def germ (hp : p ∈ R.O) := (R.metric p hp).choose_spec.choose

theorem germ_spec (hp : p ∈ R.O) :
    ∃ U, p ∈ U ∧ Chart.IsMetricOn (R.germ hp) U ∧ EqOn (R.germ hp) R.g (R.O ∩ U) ∧
      Chart.ricci (R.germ hp) p = 0 :=
  ⟨_,(R.metric p hp).choose_spec.choose_spec⟩

open scoped Classical in
def curvature (p : ChartPoint) : Tensor ChartPoint 0 4 :=
  if hp : p ∈ R.O then (Tensor.covariantEquiv _ 4).symm
    (Chart.curvature (R.germ hp) p).toMultilinearMap else 0

open scoped Classical in
def bel (p : ChartPoint) : Tensor ChartPoint 0 4 :=
  if hp : p ∈ R.O then Q (R.flat hp) basis.orientation (R.curvature p) else 0

def P (p : ChartPoint) : ChartPoint →L[ℝ] ℝ :=
  ((firstPair (R.bel p) (R.T p) (R.T p)).flip (R.T p)).toContinuousLinearMap

def insertNormSq (L : ChartPoint → ChartPoint) (p : ChartPoint) : ℝ :=
  let A := Tensor.covariantEquiv ChartPoint 3 (insertLast (R.curvature p) (L p))
  Observer.contract (Observer.form (R.g p).toBilinForm (R.T p)) basis A A

theorem bel_eq (hp : p ∈ R.O) :
    R.bel p = Q (R.flat hp) basis.orientation (R.curvature p) := dif_pos hp

theorem P_apply (p X : ChartPoint) :
    R.P p X = value (R.bel p) X (R.T p) (R.T p) (R.T p) := rfl

theorem curvature_eq (hp : p ∈ R.O) {U : Set ChartPoint}
    {G : ChartPoint → Chart.Form ChartPoint} (hG : Chart.IsMetricOn G U) (hu : p ∈ U)
    (he : EqOn G R.g (R.O ∩ U)) :
    Tensor.covariantEquiv ChartPoint 4 (R.curvature p) =
      (Chart.curvature G p).toMultilinearMap := by
  obtain ⟨V,hv,hg,hg',_⟩ := R.germ_spec hp
  have hh : EqOn (R.germ hp) G (R.O ∩ (V ∩ U)) :=
    fun x hx => (hg' ⟨hx.1,hx.2.1⟩).trans (he ⟨hx.1,hx.2.2⟩).symm
  have hc := hg.curvature_eqOn hG (R.unique.inter (hg.isOpen.inter hG.isOpen))
    (fun _ hx => hx.2.1) (fun _ hx => hx.2.2) hh (show p ∈ _ from ⟨hp,hv,hu⟩)
  rw [curvature,dif_pos hp,LinearEquiv.apply_symm_apply,hc]

theorem curvature_weyl (hp : p ∈ R.O) : IsWeyl (R.flat hp) (R.curvature p) := by
  obtain ⟨U,hu,hg,he,hv⟩ := R.germ_spec hp
  obtain ⟨b,hb,_,_⟩ := R.adapted hp
  have hc (i j k l) : entries b (R.curvature p) i j k l =
      Chart.curvatureValue (R.germ hp) p (b i) (b j) (b k) (b l) := by
    rw [entries_apply,value,R.curvature_eq hp hg hu he]
    rfl
  have ha : PairSymm (entries b (R.curvature p)) :=
    ⟨⟨fun _ _ _ _ => by rw [hc,hc,Chart.curvatureValue_swap_first],
      fun _ _ _ _ => by rw [hc,hc,hg.curvatureValue_swap_last hu]⟩,
      fun _ _ _ _ => by rw [hc,hc,hg.pair_symmetry hu]⟩
  apply isWeyl_of_entries hb
  refine ⟨ha,fun i j k l => ?_,fun j l => ?_⟩
  · rw [← cyclic_reorder ha,hc,hc,hc,hg.cyclic hu]
  · have hb' : Observer.LorentzFrame (R.germ hp p).toBilinForm b 0 := by
      rw [he ⟨hp,hu⟩]; exact hb
    have hr := hg.ricci_signed hu (b := b) (ε := WeylArray.sign)
      (fun i => (sq _).symm.trans (WeylArray.sign_sq i)) hb' (b j) (b l)
    rw [hv,zero_apply,zero_apply] at hr
    simp only [WeylArray.ricci,hc]
    exact hr.symm

theorem bel_pairs (hp : p ∈ R.O) : PairInvariant (value (R.bel p)) := by
  obtain ⟨_,hb,_,_⟩ := R.adapted hp
  rw [R.bel_eq hp]
  exact Q_pairs (R.curvature_weyl hp) hb _

theorem bel_symmetric (hp : p ∈ R.O) : TotallySymmetric (R.bel p) := by
  obtain ⟨_,hb,_,_⟩ := R.adapted hp
  rw [R.bel_eq hp]
  exact Q_symmetric (R.curvature_weyl hp) hb _

end Curvature.Bel.Region
