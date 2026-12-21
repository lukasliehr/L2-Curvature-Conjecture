import Curvature.Bel.Profile
import Curvature.Bel.Cuts.Widths
import Curvature.Bel.Region.Point
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rescaling in a single face chart

Lemma 19.30 (`st:fd021-1:chart-limit`). The open parameter set may
be any open subset of the product. All integrands are extended by
zero from their chart. On the limiting face of an unselected index
we can remove the other cutoff factors for an upper bound.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

noncomputable section

namespace Curvature.Bel.Cuts.ChartLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Profile) (S : Set ι) (i : ι)
    {U K : Set ChartPoint} {a : ChartPoint → ℝ} {g : ι → ChartPoint → ℝ}

def Z (U : Set ChartPoint) (g : ι → ChartPoint → ℝ) (i : ι) : Set ChartSpace :=
  {y | (0,y) ∈ U ∧ ∀ j, j ≠ i → 0 ≤ g j (0,y)}

def stretch (S : Set ι) (i : ι) (m : ℕ) (p : ChartPoint) : ChartPoint :=
  (width S i m * p.1,p.2)

variable (U a g) in
def integrand (m : ℕ) : ChartPoint → ℝ :=
  (stretch S i m ⁻¹' U).indicator (fun p =>
    deriv P.θ p.1 * a (stretch S i m p) *
      ∏ j ∈ Finset.univ.erase i, P.θ (g j (stretch S i m p) / width S j m))

variable (U a) in
def mainTerm (m : ℕ) : ChartPoint → ℝ :=
  (stretch S i m ⁻¹' U).indicator (fun p => deriv P.θ p.1 * a (stretch S i m p))

open Classical in
variable (U a g) in
def upper (m : ℕ) : ChartPoint → ℝ :=
  if i ∈ S then integrand P S i U a g m else
    (Prod.snd ⁻¹' Z U g i).piecewise (mainTerm P S i U a m) (integrand P S i U a g m)

variable (U a g) in
theorem upper_selected (hi : i ∈ S) (m : ℕ) :
    upper P S i U a g m = integrand P S i U a g m := if_pos hi

theorem upper_of_mem {p : ChartPoint} (hi : i ∉ S) (hy : p.2 ∈ Z U g i) (m : ℕ) :
    upper P S i U a g m p = mainTerm P S i U a m p := by
  classical
  rw [upper,if_neg hi,piecewise_eq_of_mem _ _ _ (show p ∈ Prod.snd ⁻¹' Z U g i from hy)]

theorem upper_of_notMem {p : ChartPoint} (hy : p.2 ∉ Z U g i) (m : ℕ) :
    upper P S i U a g m p = integrand P S i U a g m p := by
  classical
  by_cases hi : i ∈ S
  · rw [upper_selected _ _ _ _ _ _ hi]
  · rw [upper,if_neg hi,piecewise_eq_of_notMem _ _ _ (show p ∉ Prod.snd ⁻¹' Z U g i from hy)]

theorem integrand_eq (m : ℕ) (p : ChartPoint) :
    integrand P S i U a g m p =
      mainTerm P S i U a m p * ∏ j ∈ Finset.univ.erase i,
        P.θ (g j (stretch S i m p) / width S j m) := by
  by_cases hp : p ∈ stretch S i m ⁻¹' U
  · rw [integrand,mainTerm,indicator_of_mem hp,indicator_of_mem hp]
  · rw [integrand,mainTerm,indicator_of_notMem hp,indicator_of_notMem hp,zero_mul]

theorem integrand_le (hn : i ∉ S → ∀ p ∈ U, 0 ≤ a p) (m : ℕ) (p : ChartPoint) :
    integrand P S i U a g m p ≤ upper P S i U a g m p := by
  by_cases hi : i ∈ S
  · rw [upper_selected _ _ _ _ _ _ hi]
  by_cases hy : p.2 ∈ Z U g i
  · rw [upper_of_mem _ _ _ hi hy,integrand_eq]
    refine mul_le_of_le_one_right ?_ (Finset.prod_le_one
      (fun _ _ => P.nonneg _) (fun _ _ => P.le_one _))
    apply indicator_nonneg
    intro x hx
    exact mul_nonneg (P.deriv_nonneg _) (hn hi _ hx)
  · rw [upper_of_notMem _ _ _ hy]

theorem abs_le_main (m : ℕ) (p : ChartPoint) :
    |integrand P S i U a g m p| ≤ |mainTerm P S i U a m p| := by
  rw [integrand_eq,abs_mul,Finset.abs_prod]
  exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one
    (fun _ _ => abs_nonneg _) (fun _ _ => by rw [abs_of_nonneg (P.nonneg _)]; exact P.le_one _))

theorem abs_upper_le_main (m : ℕ) (p : ChartPoint) :
    |upper P S i U a g m p| ≤ |mainTerm P S i U a m p| := by
  by_cases hi : i ∈ S
  · rw [upper_selected _ _ _ _ _ _ hi]
    exact abs_le_main _ _ _ _ _
  by_cases hy : p.2 ∈ Z U g i
  · rw [upper_of_mem _ _ _ hi hy]
  · rw [upper_of_notMem _ _ _ hy]
    exact abs_le_main _ _ _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_stretch (m : ℕ) : Continuous (stretch S i m) :=
  (continuous_const.mul continuous_fst).prodMk continuous_snd

omit [Fintype ι] [DecidableEq ι] in
theorem stretch_tendsto (p : ChartPoint) :
    Tendsto (fun m => stretch S i m p) atTop (𝓝 (0,p.2)) :=
  (show Tendsto (fun m => width S i m * p.1) atTop (𝓝 0) by
    simpa only [zero_mul] using (width_zero S i).mul_const p.1).prodMk_nhds tendsto_const_nhds

end Curvature.Bel.Cuts.ChartLimit
