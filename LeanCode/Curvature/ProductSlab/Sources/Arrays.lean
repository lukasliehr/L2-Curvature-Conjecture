import Curvature.ProductSlab.Sources.Lists
import Curvature.Strategy.Framed.Estimates.Rules
import Curvature.Strategy.Framed.Setting

/-!
# Arrays in the local connection estimates

Definition `st:fd158-1:local-arrays`. The arrays are functions on `[0,s] × ℝ³` in the frame of a
smooth maximal vacuum Coulomb product. The arrays of `A` and `A₀` have the independent lowered
pairs, those of `F` and `q` all ordered entries. On the manifold of `st:connection:setting` they are
the entries of `st:connection:connection`, also after frame derivatives, and the values of the
indexed families of `st:fd040-1:sources` are the corresponding polynomials.
-/

open MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (Family SourceIndex SourceList evalAt lower sign)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open NormalizedPhase.Interval
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The exponent `p = 42/13`. -/
abbrev pE : ℝ≥0∞ := 42/13
/-- The exponent `s = 14/9`. -/
abbrev sE : ℝ≥0∞ := 14/9
/-- The exponent `r = 42/41`. -/
abbrev rE : ℝ≥0∞ := 42/41

/-- A smooth maximal vacuum Coulomb product on `[0,s] × ℝ³` with `0 < s ≤ 1`. -/
structure LocalProduct (s : ℝ) extends Framed s where
  time : s ≤ 1
  vacuum : toFramed.Vacuum
  maximal : toFramed.Maximal
  coulomb : toFramed.Coulomb

variable {s : ℝ}

namespace Fields

variable (B : Fields s)

/-- The ordered rotational entries `q^j_i = (A₀)^j_i`, with index `(j,i)`. -/
def q (a : Fin 3 × Fin 3) (z : ChartPoint) : ℝ := B.A 0 z a.1.succ a.2.succ

/-- The function `T n`. -/
def rateN (z : ChartPoint) : ℝ := fderivWithin ℝ B.n (slab s) z (B.T z)

/-- The array `a_i = e_i log n`. -/
def a (i : Fin 3) (z : ChartPoint) : ℝ :=
  fderivWithin ℝ (fun y => Real.log (B.n y)) (slab s) z (B.e i.succ z)

/-- The array `b_i = e_i (T n)`. -/
def b (i : Fin 3) (z : ChartPoint) : ℝ := fderivWithin ℝ B.rateN (slab s) z (B.e i.succ z)

/-- The array `Y = T A₀`. -/
def Y : Pair → ChartPoint → ℝ := B.dt B.pairs₀

/-- The array `X = (A,a)`. -/
def X : (Fin 3 × Pair) ⊕ Fin 3 → ChartPoint → ℝ := Sum.elim B.pairs B.a

/-- The array `(A,A₀)`. -/
def AA : (Fin 3 × Pair) ⊕ Pair → ChartPoint → ℝ := Sum.elim B.pairs B.pairs₀

/-- The ordered entries `(F_μν)^α_β` of `R(e_μ,e_ν)e_β = (F_μν)^α_β e_α`. -/
def F (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) (z : ChartPoint) : ℝ :=
  (B.frame z).repr (B.curvature z (B.e a.1 z) (B.e a.2.1 z) (B.e a.2.2.2 z)) a.2.2.1

/-- The array `D = (F,dA,TA,dA₀)`. -/
def D : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ⊕ ((Fin 3 × (Fin 3 × Pair)) ⊕ ((Fin 3 × Pair) ⊕
    (Fin 3 × Pair))) → ChartPoint → ℝ :=
  Sum.elim B.F (Sum.elim (B.d B.pairs) (Sum.elim (B.dt B.pairs) (B.d B.pairs₀)))

/-- The function of an index of a family, as a polynomial in the arrays and their derivatives. -/
def value : (S : Family) → S.Index → ChartPoint → ℝ
  | .space, h => fun z => B.A h.1.succ z h.2.1 h.2.2
  | .time, h => fun z => B.A 0 z h.1 h.2
  | .accel, h => B.a h
  | .curv, h => B.F h
  | .lapse, h => B.b h
  | .union S _, .inl h => value S h
  | .union _ S', .inr h => value S' h
  | .prod S S', h => fun z => value S h.1 z * value S' h.2 z
  | .d S, h => fun z => fderivWithin ℝ (value S h.2) (slab s) z (B.e h.1.succ z)
  | .T S, h => fun z => fderivWithin ℝ (value S h) (slab s) z (B.T z)

/-- The evaluation of a source list on the product. -/
def evalList {S : Family} (L : SourceList S) (z : ChartPoint) : ℝ :=
  (L.map fun x => evalAt x.2 (B.n z) * B.value S x.1 z).sum

/-- The source `f_{ι,1}` in the product coordinates. -/
def source (i : SourceIndex) : ChartPoint → ℝ := B.evalList (Connection.sourceList.{0,0,0} i)

/-- The fluxes `f_{ι,2,l}` in the product coordinates. -/
def flux (i : SourceIndex) (l : Fin 3) : ChartPoint → ℝ :=
  B.evalList (Connection.fluxList.{0,0,0} i l)

/-- The functions `w_ι` in the product coordinates. -/
def entryW : SourceIndex → ChartPoint → ℝ
  | .inl a => B.dt B.q (a.2,a.1)
  | .inr m => B.b m

/-- The mixed norm over the open time interval. -/
theorem mixed_open {ι : Type*} [Fintype ι] (h z : ℝ≥0∞) (U : ι → ChartPoint → ℝ) :
    B.mixed h z U = eLpNorm (fun t => eLpNorm (fun x => √(∑ i, U i (t,x) ^ 2)) z (B.leaf t)) h
      (volume.restrict (Ioo 0 s)) := by
  rw [mixed,restrict_Ioo_eq_restrict_Icc]

/-- The array of second derivatives is `(e_i e_j U)_{ij}`. -/
theorem second_apply {ι : Type*} (U : ι → ChartPoint → ℝ) (i j : Fin 3) (k : ι) (z : ChartPoint) :
    B.d (B.d U) (i,j,k) z = fderivWithin ℝ (fun y => fderivWithin ℝ (U k) (slab s) y (B.e j.succ y))
      (slab s) z (B.e i.succ z) := rfl

end Fields

namespace Framed

variable (B : Framed s) {z : ChartPoint}

section Regular

variable {ι : Type*} {U : ι → ChartPoint → ℝ}

theorem timeArray_smooth (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (i : ι) :
    ContDiffOn ℝ ∞ (B.dt U i) (slab s) := B.dT_smooth (hU i)

theorem q_smooth (a : Fin 3 × Fin 3) : ContDiffOn ℝ ∞ (B.q a) (slab s) := B.A_smooth _ _ _

theorem rateN_smooth : ContDiffOn ℝ ∞ B.rateN (slab s) := B.dT_smooth B.lapse_smooth

theorem a_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (B.a i) (slab s) :=
  B.ds_smooth (B.lapse_smooth.log fun _ hz => (B.n_pos hz).ne') i

theorem b_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (B.b i) (slab s) := B.ds_smooth B.rateN_smooth i

theorem Y_smooth (a : Pair) : ContDiffOn ℝ ∞ (B.Y a) (slab s) :=
  B.timeArray_smooth B.pairs₀_smooth a

theorem X_smooth (a : (Fin 3 × Pair) ⊕ Fin 3) : ContDiffOn ℝ ∞ (B.X a) (slab s) := by
  rcases a with a | a
  exacts [B.pairs_smooth a,B.a_smooth a]

theorem AA_smooth (a : (Fin 3 × Pair) ⊕ Pair) : ContDiffOn ℝ ∞ (B.AA a) (slab s) := by
  rcases a with a | a
  exacts [B.pairs_smooth a,B.pairs₀_smooth a]

/-- Raising the first matrix index of the curvature changes only a sign. -/
theorem F_eq (hz : z ∈ slab s) (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    B.F a z = sign a.2.2.1 * B.R a z := B.repr_eq hz _ _

theorem F_smooth (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ContDiffOn ℝ ∞ (B.F a) (slab s) :=
  (contDiffOn_const.mul (B.R_smooth a)).congr fun _ hz => B.F_eq hz a

theorem D_smooth (a) : ContDiffOn ℝ ∞ (B.D a) (slab s) := by
  rcases a with a | a | a | a
  exacts [B.F_smooth a,B.d_smooth B.pairs_smooth a,B.timeArray_smooth B.pairs_smooth a,
    B.d_smooth B.pairs₀_smooth a]

theorem value_smooth : ∀ (S : Family) (h : S.Index), ContDiffOn ℝ ∞ (B.value S h) (slab s)
  | .space, _ => B.A_smooth _ _ _
  | .time, _ => B.A_smooth _ _ _
  | .accel, h => B.a_smooth h
  | .curv, h => B.F_smooth h
  | .lapse, h => B.b_smooth h
  | .union S _, .inl h => value_smooth S h
  | .union _ S', .inr h => value_smooth S' h
  | .prod S S', h => (value_smooth S h.1).mul (value_smooth S' h.2)
  | .d S, h => B.ds_smooth (value_smooth S h.2) h.1
  | .T S, h => B.dT_smooth (value_smooth S h)

end Regular

section Entries

/-- The acceleration entries are boost entries of `A₀`. -/
theorem a_eq (hz : z ∈ slab s) (i : Fin 3) : B.a i z = -B.conn 0 0 i.succ z := by
  rw [B.conn_skew hz,neg_neg]
  refine (B.log_lapse hz i).trans ?_
  simp [aa,Fields.conn,lower,sign]

theorem a_pair (hz : z ∈ slab s) (i : Fin 3) :
    B.a i z = -B.pairs₀ ⟨(0,i.succ),i.succ_pos⟩ z := B.a_eq hz i

/-- The length of `(A,a)` is at most the one of `(A,A₀)`. -/
theorem X_le (hz : z ∈ slab s) : len B.X z ≤ len B.AA z := by
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine add_le_add le_rfl ?_
  have hi : Function.Injective fun i : Fin 3 => (⟨(0,i.succ),i.succ_pos⟩ : Pair) := fun i j h =>
    Fin.succ_injective _ (congrArg (fun a : Pair => a.val.2) h)
  calc ∑ i, B.X (.inr i) z ^ 2 = ∑ i : Fin 3, B.pairs₀ ⟨(0,i.succ),i.succ_pos⟩ z ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          change B.a i z ^ 2 = _
          rw [B.a_pair hz,neg_sq]
    _ = ∑ a ∈ Finset.univ.image fun i : Fin 3 => (⟨(0,i.succ),i.succ_pos⟩ : Pair),
          B.pairs₀ a z ^ 2 :=
        (Finset.sum_image (f := fun a : Pair => B.pairs₀ a z ^ 2) fun i _ j _ h => hi h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

end Entries

section Setting

variable {B} {hm : B.Maximal} (y : B.times × Angular.Space)

theorem setting_lapse : Curvature.lapse NormalizedPhase.Interval.model B.field
    (NormalizedPhase.Product.cutClock B.times) y = B.n (incl y) :=
  SlabMetric.lapse_eq B.slabMetric y

theorem setting_ds {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab s)) (i : Fin 3) :
    (setting hm).d (f ∘ incl) y i = B.ds f i (incl y) := setting_D hf i.succ y

theorem setting_dT {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab s)) :
    (setting hm).T (f ∘ incl) y = B.dT f (incl y) := by
  refine (setting_D hf 0 y).trans ?_
  rw [B.e_zero (incl_slab y)]
  rfl

/-- The entries of the curvature form. -/
theorem setting_F (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    (setting hm).F a.1 a.2.1 y a.2.2.1 a.2.2.2 = B.F a (incl y) := by
  rw [B.F_eq (incl_slab y)]
  refine ((setting hm).Fform_entry y _ _ _ _).trans (congrArg (sign a.2.2.1 * ·) ?_)
  refine (field_four y _ _ _ _).trans ?_
  rw [dι_e,dι_e,dι_e,dι_e]
  rfl

theorem setting_q (a : Fin 3 × Fin 3) : (setting hm).q y a.1 a.2 = B.q a (incl y) :=
  congrArg (fun M : Connection.Mat => M a.1.succ a.2.succ) (setting_A 0 y)

theorem setting_a (i : Fin 3) : (setting hm).a i y = B.a i (incl y) := by
  rw [Connection.Setting.acceleration_log]
  refine Eq.trans ?_ (setting_ds (hm := hm) y
    (B.lapse_smooth.log fun _ hz => (B.n_pos hz).ne') i)
  congr 1
  exact funext fun x => congrArg Real.log (setting_lapse x)

theorem setting_rateN : (setting hm).T (Curvature.lapse NormalizedPhase.Interval.model B.field
    (NormalizedPhase.Product.cutClock B.times)) = B.rateN ∘ incl := by
  rw [show Curvature.lapse NormalizedPhase.Interval.model B.field
    (NormalizedPhase.Product.cutClock B.times) = B.n ∘ incl from funext setting_lapse]
  exact funext fun x => setting_dT x B.lapse_smooth

theorem setting_b (i : Fin 3) : (setting hm).d ((setting hm).T
    (Curvature.lapse NormalizedPhase.Interval.model B.field
      (NormalizedPhase.Product.cutClock B.times))) y i = B.b i (incl y) := by
  rw [setting_rateN]
  exact setting_ds y B.rateN_smooth i

/-- The values of the indexed families on the manifold are the ones on the product. -/
theorem setting_value (hm : B.Maximal) : ∀ (S : Family) (h : S.Index),
    (setting hm).value S h = B.value S h ∘ incl
  | .space, h => funext fun x => congrArg (fun M : Connection.Mat => M h.2.1 h.2.2)
      (setting_A h.1.succ x)
  | .time, h => funext fun x => congrArg (fun M : Connection.Mat => M h.1 h.2) (setting_A 0 x)
  | .accel, h => funext fun x => ((setting hm).ev_a x h).trans (setting_a x h)
  | .curv, h => funext fun x => (congrArg (fun U : Connection.Mat => U h.2.2.1 h.2.2.2)
      ((setting hm).evm_F (p := x) h.1 h.2.1)).trans (setting_F x h)
  | .lapse, h => funext fun x => setting_b x h
  | .union S _, .inl h => setting_value hm S h
  | .union _ S', .inr h => setting_value hm S' h
  | .prod S S', h => funext fun x => congrArg₂ (· * ·) (congrFun (setting_value hm S h.1) x)
      (congrFun (setting_value hm S' h.2) x)
  | .d S, h => funext fun x => by
      change (setting hm).d ((setting hm).value S h.2) x h.1 = _
      rw [setting_value hm S h.2]
      exact setting_ds x (B.value_smooth S h.2) h.1
  | .T S, h => funext fun x => by
      change (setting hm).T ((setting hm).value S h) x = _
      rw [setting_value hm S h]
      exact setting_dT x (B.value_smooth S h)

theorem setting_eval {S : Family} (L : SourceList S) :
    (setting hm).eval L = B.evalList L ∘ incl := by
  refine funext fun x => congrArg List.sum (List.map_congr_left fun a _ => ?_)
  rw [setting_value hm,setting_lapse]
  rfl

theorem setting_source (i : SourceIndex) :
    (setting hm).temporalSource i = B.source i ∘ incl := setting_eval _

theorem setting_flux (i : SourceIndex) (l : Fin 3) :
    (setting hm).temporalFlux i l = B.flux i l ∘ incl := setting_eval _

theorem setting_entry : ∀ i : SourceIndex, (setting hm).temporalEntry i = B.entryW i ∘ incl
  | .inl a => funext fun x => by
      change (setting hm).T (fun p => (setting hm).q p a.2 a.1) x = _
      rw [show (fun p => (setting hm).q p a.2 a.1) = B.q (a.2,a.1) ∘ incl from
        funext fun p => setting_q p (a.2,a.1)]
      exact setting_dT x (B.q_smooth _)
  | .inr m => funext fun x => setting_b x m

end Setting

end Framed

end Curvature.Optical.Lapse
