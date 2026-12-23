import Curvature.Connection.Buffer.Multiplier
import Curvature.Connection.Buffer.Window
import Curvature.Elliptic.Space
import Curvature.Measure.Mollifier.Product
import Curvature.Sobolev.Gradient

/-!
# The coordinate class `H¹` as a graph and as a list of partial derivatives

For Lemmas `st:fd043-1:window-spaces` and `st:fd043-1:window-implicit`. The space `H1 ℝ W` keeps
a function with its weak gradient, `Connection.Buffer.H 1 W` keeps the list of its weak partial
derivatives. They are isomorphic, so multiplication by bounded `C¹` fields and smooth paths are
available on the first space.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Window

open Connection.Buffer (H Cb zero)
open Elliptic (H1 Form L2Field WeakGradient)
open Sobolev (axis HasWeakDeriv HasWeakPartial HasL2Partials MultiIndex coordinateDirections)
open Weighted (X JetIndex degree)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The index of a first derivative. -/
def firstIndex (i : Fin 3) : JetIndex 1 :=
  ⟨Pi.single i 1, Weighted.mem_indices.mpr (by simp [degree, Finset.sum_pi_single'])⟩

theorem first_directions (i : Fin 3) :
    coordinateDirections (Pi.single i 1 : MultiIndex 3) = [axis i] :=
  List.perm_singleton.mp (Sobolev.single_coordinate_perm i).symm

theorem index_cases (α : JetIndex 1) : α = zero 1 ∨ ∃ i, α = firstIndex i := by
  obtain ⟨α, hα⟩ := α
  have h : ∑ j, α j ≤ 1 := Weighted.mem_indices.mp hα
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · refine Or.inl (Subtype.ext (funext fun j => ?_))
    exact (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    refine Or.inr ⟨i, Subtype.ext (funext fun j => ?_)⟩
    change α j = (Pi.single i 1 : MultiIndex 3) j
    have hs := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
    have h1 : α i = 1 := by omega
    have h0 : ∑ j ∈ Finset.univ.erase i, α j = 0 := by omega
    by_cases hj : j = i
    · rw [hj, Pi.single_eq_same, h1]
    · rw [Pi.single_eq_of_ne hj]
      exact (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-- The inclusion of a value in the slot `i`. -/
def slotL (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (i : Fin 3) : W →L[ℝ] Form W :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => W).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => W) i)

omit [FiniteDimensional ℝ W] in
theorem sum_slotL (w : Fin 3 → W) : ∑ i, slotL W i (w i) = WithLp.toLp 2 w := by
  refine PiLp.ext fun j => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine (Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h).trans ?_
  · exact Pi.single_eq_of_ne (M := fun _ : Fin 3 => W) hi.symm _
  · exact Pi.single_eq_same (M := fun _ : Fin 3 => W) j _

/-- The gradient assembled from the first partial derivatives. -/
def gradientMap (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : H 1 W →L[ℝ] L2Field (Form W) :=
  ∑ i, ((slotL W i).compLpL 2 volume).comp (H.read (firstIndex i))

theorem gradientMap_ae (u : H 1 W) :
    ⇑(gradientMap W u) =ᵐ[volume] fun x => WithLp.toLp 2 fun i => H.read (firstIndex i) u x := by
  rw [gradientMap, _root_.sum_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i : Fin 3) := (slotL W i).coeFn_compLp (H.read (firstIndex i) u)
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [Finset.sum_apply, ← sum_slotL]
  exact Finset.sum_congr rfl fun i _ => hx i

theorem gradientMap_weak (u : H 1 W) : WeakGradient ⊤ (H.value 1 u) (gradientMap W u) := by
  refine ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun i => ?_⟩
  have h := H.weak_partial u (firstIndex i)
  rw [HasWeakPartial, show (firstIndex i).val = Pi.single i 1 from rfl, first_directions] at h
  refine h.congr EventuallyEq.rfl (ae_restrict_of_ae ?_)
  filter_upwards [gradientMap_ae u] with x hx
  rw [hx]

/-- The graph of the weak gradient of a list of partial derivatives. -/
def toGraph (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : H 1 W →L[ℝ] H1 ℝ W :=
  (((WithLp.prodContinuousLinearEquiv 1 ℝ (L2Field W) (L2Field (Form W))).symm :
    L2Field W × L2Field (Form W) →L[ℝ] _).comp ((H.value 1).prod (gradientMap W))).codRestrict _
      gradientMap_weak

theorem toGraph_value (u : H 1 W) : (toGraph W u).value = H.value 1 u := rfl
theorem toGraph_gradient (u : H 1 W) : (toGraph W u).gradient = gradientMap W u := rfl

theorem partials_of_graph (h : H1 ℝ W) : HasL2Partials 1 h.value := by
  intro α hα
  rcases index_cases ⟨α, hα⟩ with he | ⟨i, he⟩
  · obtain rfl := congrArg Subtype.val he
    refine ⟨h.value, ?_⟩
    rw [HasWeakPartial, show (zero 1).val = (0 : MultiIndex 3) from rfl,
      Sobolev.coordinateDirections_zero]
    exact HasWeakDeriv.refl h.weak.1
  · obtain rfl := congrArg Subtype.val he
    let T : Form W →L[ℝ] W := PiLp.proj 2 (fun _ : Fin 3 => W) i
    refine ⟨T.compLp h.gradient, ?_⟩
    rw [HasWeakPartial, show (firstIndex i).val = Pi.single i 1 from rfl, first_directions]
    exact (h.weak.2 i).congr EventuallyEq.rfl (ae_restrict_of_ae
      ((T.coeFn_compLp h.gradient).mono fun _ hx => hx.symm))

/-- The two descriptions of `H¹` are isomorphic. -/
def graphEquiv (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : H 1 W ≃L[ℝ] H1 ℝ W :=
  ContinuousLinearEquiv.ofBijective (toGraph W)
    (LinearMap.ker_eq_bot.mpr fun _ _ h => H.ext (congrArg H1.value h))
    (LinearMap.range_eq_top.mpr fun h => by
      obtain ⟨u, hu⟩ := (H.exists_iff 1 h.value).mpr (partials_of_graph h)
      exact ⟨u, H1.ext hu⟩)

theorem graphEquiv_value (u : H 1 W) : (graphEquiv W u).value = H.value 1 u := rfl
theorem graphEquiv_gradient (u : H 1 W) : (graphEquiv W u).gradient = gradientMap W u := rfl

theorem graphEquiv_symm_value (h : H1 ℝ W) : H.value 1 ((graphEquiv W).symm h) = h.value := by
  rw [← graphEquiv_value, ContinuousLinearEquiv.apply_symm_apply]

end Curvature.Coulomb.Window
