import Curvature.Terminal.System
import Curvature.Terminal.UnitSystem.Jets

/-!
# The columns of a terminal datum

Steps 1 and 3 of `st:terminal-all:elliptic-step`. The metric, the second
form and the curvature of a terminal datum solve the first-order system
on the ball of radius three. The inputs of the interpolation come from
the low norms and from the assumed top norm. Every derivative of highest
order of the metric or of the second form is the outer derivative of an
ordered derivative of a column.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open Calculus.ProductDerivative (Index Field Word Data ordered)
open DivCurl (TimeOrientation MaximalVacuum)
open Interpolation (Near)
open RicciCoordinates (part part_coord)
open Weighted (vol degree unweightedNorm jetCount)
local notation "I" => 𝓘(ℝ,X)

section Entries

variable {O : Set X} {A K : Field} (hD : Data O A K)
include hD

theorem entry_smooth (p q : Spatial) : ContDiffOn ℝ ∞ (fun x => A x p q) O :=
  RicciCoordinates.coord_regular hD.metric p q

/-- The entries of a gradient column as derivatives of an entry of `g-e`. -/
theorem gradient_entry (i : Pair) (b : Spatial) :
    EqOn ((column (.inl i) b).value A K) (part b fun x => difference A x i) O := by
  intro x hx
  have hd : DifferentiableAt ℝ A x :=
    (hD.metric.contDiffAt (hD.openSet.mem_nhds hx)).differentiableAt (by simp)
  change part b A x i.1 i.2 = fderiv ℝ (fun y => A y i.1 i.2 - (1 : Block) i.1 i.2) x _
  rw [fderiv_sub_const]
  exact (part_coord hd b i.1 i.2).symm

/-- The curl of a gradient vanishes. -/
theorem gradient_curl (i : Pair) (a b : Spatial) {x : X} (hx : x ∈ O) :
    part a ((column (.inl i) b).value A K) x = part b ((column (.inl i) a).value A K) x := by
  have he (b : Spatial) : EqOn ((column (.inl i) b).value A K)
      (part b fun x => A x i.1 i.2) O := by
    intro x hx
    have hd : DifferentiableAt ℝ A x :=
      (hD.metric.contDiffAt (hD.openSet.mem_nhds hx)).differentiableAt (by simp)
    exact (part_coord hd b i.1 i.2).symm
  have h₁ := ordered_congr hD.openSet (he b) [a] hx
  have h₂ := ordered_congr hD.openSet (he a) [b] hx
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  exact ordered_swap hD.openSet (entry_smooth hD i.1 i.2) b a [] hx

end Entries

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {h : MaximalVacuum (E := X) g j T o}
    {χ : OpenPartialHomeomorph M X}
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {m : ℕ} {η : ℝ}

/-- The first-order system of a terminal datum on `B₃`. -/
theorem fields (S : Setting h χ m η) :
    Fields (ball 0 3) (metric (g := g) (j := j) χ) (second h χ) (curvature h χ) := by
  have hsub : ball (0:X) 3 ⊆ χ.target := ball_subset_closedBall.trans S.target
  have hD := chart_data h χ S.chart
  have hD' : Data (ball 0 3) (metric (g := g) (j := j) χ) (second h χ) :=
    ⟨isOpen_ball,hD.metric.mono hsub,hD.second.mono hsub,fun x hx => hD.positive x (hsub hx)⟩
  refine ⟨hD',fun a => (curvature_smooth h χ S.chart a).mono hsub,fun x hx c => ?_,
    fun x hx c a b => ?_⟩
  · have hs := system.1 S x hx
    cases c with
    | inl i =>
      have h₁ := hs.electric i.1 i.2
      have h₂ : ∑ a, ∑ b, (metric (g := g) (j := j) χ x)⁻¹ a b *
          part a ((column (.inl i) b).value (metric (g := g) (j := j) χ) (second h χ)) x =
          ∑ a, ∑ b, (metric (g := g) (j := j) χ x)⁻¹ a b * part a (part b fun y =>
            difference (metric (g := g) (j := j) χ) y (i.1,i.2)) x :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          congrArg _ (ordered_congr isOpen_ball (gradient_entry hD' i b) [a] hx)
      rw [h₂,h₁]
      simp only [source,divergenceError]
      ring
    | inr l =>
      refine (hs.divergence l).trans ?_
      simp only [source,divergenceError,zero_mul,zero_add]
  · have hs := system.1 S x hx
    cases c with
    | inl i =>
      rw [gradient_curl hD' i a b hx,sub_self]
      simp [rotation,curlError]
    | inr l =>
      refine (hs.codazzi a b l).trans ?_
      simp only [rotation,curlError]
      ring

/-- The interpolation inputs of a terminal datum. -/
theorem inputs (S : Setting h χ m η) {t R : ℝ} (ht : t ≤ 3)
    (hX : Xsize h χ m t ≤ ENNReal.ofReal (η * R ^ (2*m))) :
    Inputs m η R t (metric (g := g) (j := j) χ) (second h χ) := by
  have hball : closedBall (0:X) t ⊆ χ.target :=
    (closedBall_subset_closedBall ht).trans S.target
  have hf := metric_smooth h χ S.chart
  have hk := second_smooth h χ S.chart
  have hlow : Xsize h χ 0 t ≤ ENNReal.ofReal η := by
    refine le_trans ?_ ((self_le_add_right _ _).trans S.small)
    exact add_le_add (H_mono ht χ.open_target S.target hf 2)
      (H_mono ht χ.open_target S.target hk 1)
  refine ⟨fun i => ⟨.inr rfl,⟨_,χ.open_target,hball,hf i⟩,?_,?_⟩,
    fun i => ⟨.inl rfl,⟨_,χ.open_target,hball,hk i⟩,?_,?_⟩⟩
  · refine le_trans ?_ ((self_le_add_right _ _).trans hlow)
    exact Finset.single_le_sum (f := fun i => unweightedNorm (Weighted.ball t) 2
      fun x => difference (metric (g := g) (j := j) χ) x i) (fun _ _ => zero_le)
      (Finset.mem_univ i)
  · refine le_trans ?_ ((self_le_add_right _ _).trans hX)
    rw [Nat.add_comm 2 m]
    exact Finset.single_le_sum (f := fun i => unweightedNorm (Weighted.ball t) (m+2)
      fun x => difference (metric (g := g) (j := j) χ) x i) (fun _ _ => zero_le)
      (Finset.mem_univ i)
  · refine le_trans ?_ ((self_le_add_left _ _).trans hlow)
    exact Finset.single_le_sum (f := fun i => unweightedNorm (Weighted.ball t) 1
      fun x => matrix (second h χ) x i) (fun _ _ => zero_le) (Finset.mem_univ i)
  · refine le_trans ?_ ((self_le_add_left _ _).trans hX)
    rw [Nat.add_comm 1 m]
    exact Finset.single_le_sum (f := fun i => unweightedNorm (Weighted.ball t) (m+1)
      fun x => matrix (second h χ) x i) (fun _ _ => zero_le) (Finset.mem_univ i)

section Top

variable {A B : Field} {s : ℝ} {C : ℝ≥0∞}

/-- All orders of one entry of `g-e` on a ball, from the lower orders and
from the outer derivatives of the gradient columns. -/
theorem metric_top (hD : Data (ball 0 3) A B) (hs : s ≤ 3) (i : Pair)
    (hlow : unweightedNorm (Weighted.ball s) (m+1) (fun x => difference A x i) ≤ C)
    (htop : ∀ W : Word, W.length = m → ∀ a b, eLpNorm (part a (ordered W
      ((column (.inl i) b).value A B))) 2 (vol (Weighted.ball s)) ≤ C) :
    unweightedNorm (Weighted.ball s) (m+2) (fun x => difference A x i) ≤ jetCount (m+2) * C := by
  have hsub : (Weighted.ball s : Set X) ⊆ ball 0 3 := (ball_eq s).le.trans (ball_subset_ball hs)
  have hf : ContDiffOn ℝ ∞ (fun x => difference A x i) (Weighted.ball s) :=
    ((entry_smooth hD i.1 i.2).sub contDiffOn_const).mono hsub
  refine Weighted.unweightedNorm_le_of_partials fun α => ?_
  by_cases hα : degree α.val ≤ m+1
  · exact (Weighted.partial_le_unweightedNorm _ _ hα).trans hlow
  obtain ⟨W,hW,he⟩ := derivative_ordered hf α.val
  have hl : W.length = m+2 := by
    have := Weighted.mem_indices.mp α.property
    omega
  obtain _ | ⟨a,W⟩ := W
  · simp at hl
  obtain rfl | ⟨V,b,rfl⟩ := W.eq_nil_or_concat
  · simp at hl
  have hV : V.length = m := by simpa using hl
  rw [eLpNorm_congr_ae he]
  refine (eLpNorm_congr_ae ?_).trans_le (htop V hV a b)
  filter_upwards [ae_restrict_mem (Weighted.ball s).isOpen.measurableSet] with x hx
  have ha : ordered (a::(V.concat b)) (fun x => difference A x i) =
      ordered (a::V) (part b fun x => difference A x i) := by
    rw [List.concat_eq_append,← List.cons_append,ordered,List.map_append,directional_append]
    rfl
  rw [ha]
  exact (ordered_congr isOpen_ball (gradient_entry hD i b) (a::V) (hsub hx)).symm

/-- All orders of one entry of `k`. -/
theorem second_top (hD : Data (ball 0 3) A B) (hs : s ≤ 3) (i : Pair)
    (hlow : unweightedNorm (Weighted.ball s) m (fun x => matrix B x i) ≤ C)
    (htop : ∀ W : Word, W.length = m → ∀ a, eLpNorm (part a (ordered W
      ((column (.inr i.2) i.1).value A B))) 2 (vol (Weighted.ball s)) ≤ C) :
    unweightedNorm (Weighted.ball s) (m+1) (fun x => matrix B x i) ≤ jetCount (m+1) * C := by
  have hsub : (Weighted.ball s : Set X) ⊆ ball 0 3 := (ball_eq s).le.trans (ball_subset_ball hs)
  have hf : ContDiffOn ℝ ∞ (fun x => matrix B x i) (Weighted.ball s) :=
    (RicciCoordinates.coord_regular hD.second i.1 i.2).mono hsub
  refine Weighted.unweightedNorm_le_of_partials fun α => ?_
  by_cases hα : degree α.val ≤ m
  · exact (Weighted.partial_le_unweightedNorm _ _ hα).trans hlow
  obtain ⟨W,hW,he⟩ := derivative_ordered hf α.val
  have hl : W.length = m+1 := by
    have := Weighted.mem_indices.mp α.property
    omega
  obtain _ | ⟨a,W⟩ := W
  · simp at hl
  rw [eLpNorm_congr_ae he]
  exact htop W (by simpa using hl) a

end Top

end Curvature.Terminal.UnitSystem
