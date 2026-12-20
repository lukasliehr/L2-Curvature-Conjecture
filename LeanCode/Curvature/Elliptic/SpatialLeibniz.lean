import Curvature.Elliptic.Conventions
import Curvature.Weighted.WeakCalculus.Product
import Curvature.Measure.Mollifier.Product

/-!
# Spatial Leibniz rule with one smooth factor

Lemma 7.18 (`st:fd007-1:spatial-leibniz`, part02.tex lines 3539–3582).
The second field and all its weak derivatives need only be locally
integrable. An arbitrary representative can be used at every index,
including zero. The first-order rule expands only the smooth factor
in a fixed finite basis.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff

noncomputable section

namespace Curvature.Elliptic

open Sobolev Mixed

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]
    {a : Field V} {w dw : Field W} {i : Index} {j : ℕ}

private def coord (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (l : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (e.coord l)

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z] in
private theorem expansion (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (B : V →L[ℝ] W →L[ℝ] Z) (x : V) (y : W) :
    ∑ l, coord e l x • B (e l) y = B x y := by
  conv_rhs => rw [← e.sum_repr x, map_sum]
  simp only [map_smul, sum_apply, smul_apply]
  rfl

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z] in
theorem smooth_factor_integrable (B : V →L[ℝ] W →L[ℝ] Z)
    (ha : Continuous a) (hw : LocallyIntegrableOn w univ volume) :
    LocallyIntegrableOn (fun x => B (a x) (w x)) univ volume := by
  let e := Module.finBasis ℝ V
  have hc (l : Fin (Module.finrank ℝ V)) :
      LocallyIntegrable (fun x => coord e l (a x) • B (e l) (w x)) volume :=
    locallyIntegrableOn_univ.mp (locallyIntegrableOn_smul (Ω := ⊤)
      ((B (e l)).locallyIntegrableOn_comp hw) ((coord e l).continuous.comp ha).continuousOn)
  apply locallyIntegrableOn_univ.mpr
  simpa only [expansion] using locallyIntegrable_finsetSum Finset.univ (fun l _ => hc l)

theorem spatial_first (B : V →L[ℝ] W →L[ℝ] Z) (ha : ContDiff ℝ ∞ a)
    (hw : Partial ⊤ i w dw) :
    Partial ⊤ i (fun x => B (a x) (w x))
      (fun x => B (a x) (dw x) + B (fderiv ℝ a x (axis i)) (w x)) := by
  let e := Module.finBasis ℝ V
  have h (l : Fin (Module.finrank ℝ V)) :=
    (hw.postcomp (B (e l))).mul_cutoff ((coord e l).contDiff.comp ha).contDiffOn
  have he (l : Fin (Module.finrank ℝ V)) (x : Point) :
      fderiv ℝ (coord e l ∘ a) x (axis i) = coord e l (fderiv ℝ a x (axis i)) := by
    rw [((coord e l).hasFDerivAt.comp x ((ha.differentiable (by simp)) x).hasFDerivAt).fderiv]
    rfl
  have hh := HasWeakDeriv.finset_sum Finset.univ (fun l _ => h l)
  simp only [he, Function.comp_apply, Finset.sum_add_distrib, expansion] at hh
  exact hh

def spatialExpansion (B : V →L[ℝ] W →L[ℝ] Z) (a : Field V)
    (D : MultiIndex 3 → Field W) (α : MultiIndex 3) : Field Z :=
  fun x => ∑ β ∈ subindices α, binomial α β • B (derivs axis β a x) (D (α-β) x)

omit [FiniteDimensional ℝ W] in
private theorem partial_step {D : MultiIndex 3 → Field W}
    (hw : ∀ α, Weighted.degree α ≤ j → HasWeakPartial ⊤ α w (D α))
    {α : MultiIndex 3} (hα : Weighted.degree α + 1 ≤ j) (i : Index) :
    Partial ⊤ i (D α) (D (α + unitIndex i)) :=
  HasWeakDeriv.of_append (hw α ((Nat.le_succ _).trans hα))
    (HasWeakDeriv.perm (hw (α + unitIndex i) (by rwa [Weighted.degree_step]))
      (Weighted.coordinateDirections_step _ _))

theorem spatial_expansion_step (B : V →L[ℝ] W →L[ℝ] Z) (ha : ContDiff ℝ ∞ a)
    {D : MultiIndex 3 → Field W}
    (hw : ∀ α, Weighted.degree α ≤ j → HasWeakPartial ⊤ α w (D α))
    {α : MultiIndex 3} (hα : Weighted.degree α + 1 ≤ j) (i : Index) :
    Partial ⊤ i (spatialExpansion B a D α) (spatialExpansion B a D (α + unitIndex i)) := by
  let H (β γ : MultiIndex 3) (x : Point) := B (derivs axis β a x) (D γ x)
  have hs (β : MultiIndex 3) (_ : β ∈ subindices α) :
      Partial ⊤ i (fun x => binomial α β • H β (α-β) x)
        (fun x => binomial α β • (H β (α-β+unitIndex i) x + H (β+unitIndex i) (α-β) x)) := by
    have hh : Weighted.degree (α-β) ≤ Weighted.degree α :=
      Weighted.degree_mono (fun _ => Nat.sub_le _ _)
    have hβ := partial_step hw (α := α-β) (by omega) i
    have h := (spatial_first B
      (contDiffOn_univ.mp (smooth_derivs axis ha.contDiffOn isOpen_univ β)) hβ).smul (binomial α β : ℝ)
    simp only [Nat.cast_smul_eq_nsmul] at h
    refine h.congr EventuallyEq.rfl (.of_forall fun x => ?_)
    dsimp only [H]
    rw [derivs_step axis ha.contDiffOn isOpen_univ β i (mem_univ x)]
  refine (HasWeakDeriv.finset_sum _ (u := fun β x => binomial α β • H β (α-β) x)
    (w := fun β x => binomial α β • (H β (α-β+unitIndex i) x + H (β+unitIndex i) (α-β) x))
    hs).congr EventuallyEq.rfl (.of_forall fun x => ?_)
  exact (sum_binomial_step α i (fun β γ => H β γ x)).symm

/-- The asserted finite sum is itself a locally integrable weak derivative. -/
theorem spatial_leibniz (B : V →L[ℝ] W →L[ℝ] Z) (ha : ContDiff ℝ ∞ a)
    {D : MultiIndex 3 → Field W}
    (hw : ∀ α, Weighted.degree α ≤ j → HasWeakPartial ⊤ α w (D α))
    {α : MultiIndex 3} (hα : Weighted.degree α ≤ j) :
    HasWeakPartial ⊤ α (fun x => B (a x) (w x)) (spatialExpansion B a D α) := by
  induction α using index_induction with
  | base =>
    obtain ⟨hl, he⟩ := weakPartial_zero_iff.mp (hw 0 (by simp))
    refine weakPartial_zero_iff.mpr ⟨smooth_factor_integrable B ha.continuous hl, ?_⟩
    filter_upwards [he] with x hx
    simp [spatialExpansion, hx, show (0 : MultiIndex 3) - 0 = 0 from funext fun _ => rfl]
  | step α i ih =>
    rw [Weighted.degree_step] at hα
    exact (HasWeakDeriv.append (ih ((Nat.le_succ _).trans hα))
      (spatial_expansion_step B ha hw hα i)).perm (Weighted.coordinateDirections_step α i).symm

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z] in
theorem spatial_leibniz_classical (B : V →L[ℝ] W →L[ℝ] Z) (ha : ContDiff ℝ ∞ a)
    (hw : ContDiff ℝ ∞ w) (α : MultiIndex 3) (x : Point) :
    derivs axis α (fun y => B (a y) (w y)) x =
      ∑ β ∈ subindices α, binomial α β • B (derivs axis β a x) (derivs axis (α-β) w x) :=
  product_open B axis isOpen_univ ha.contDiffOn hw.contDiffOn α (mem_univ x)

end Curvature.Elliptic
