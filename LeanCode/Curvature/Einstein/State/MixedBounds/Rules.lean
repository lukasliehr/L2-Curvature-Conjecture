import Curvature.Einstein.State.MixedBounds.Chain

/-!
# Spatial differentiation at a fixed time order

For `st:a15-wave:iteration`, a spatial derivative of a coefficient
inserts a spatial row of the state. Apply the spatial Leibniz rule
to the resulting expressions. The total number of spatial derivatives
on the state factors grows by at most one for each step.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.MixedBounds

open Reduction (E State)
open Commutator (Slice Bound degree_split jet_apply jet_space jet_sum jet_sub jet_linear
  smooth_coeff coeff_derivative)
open Weighted (degree)
open Sobolev (MultiIndex axis)
open Mixed (derivs subindices unitIndex)

variable {L : Region} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- At time order k, control all spatial derivatives simultaneously.
The spatial multi-index contributes its degree to both upper bounds. -/
structure Rule (k d n m : ℕ) (u : Slice L → Domain → V) : Prop where
  smooth : ∀ Z, ContDiff ℝ ∞ (u Z)
  jet : ∀ α : MultiIndex 3,
    Chain k (d + degree α) n (m + degree α) (fun Z => derivs axis α (u Z))

/-- The order-zero statement in space is sufficient for arbitrary
smooth coefficients. -/
def Coefficients (L : Region) (k : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E → V),
    ContDiffOn ℝ ∞ f Reduction.domain → Chain k 0 0 0 (fun Z : Slice L => f ∘ Z.G)

variable {k d d' n n' m m' : ℕ} {u v : Slice L → Domain → V}

namespace Rule

theorem mono (hu : Rule k d n m u) (hd : d ≤ d') (hn : n' ≤ n) (hm : m ≤ m') :
    Rule k d' n' m' u :=
  ⟨hu.smooth,fun α => (hu.jet α).mono (by omega) hn (by omega)⟩

theorem sub (hu : Rule k d n m u) (hv : Rule k d n m v) : Rule k d n m (u-v) :=
  ⟨fun Z => (hu.smooth Z).sub (hv.smooth Z),fun α =>
    ((hu.jet α).sub (hv.jet α)).congr (fun Z => congrFun (jet_sub (hu.smooth Z) (hv.smooth Z) α))⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Slice L → Domain → V)
    (hf : ∀ i ∈ s, Rule k d n m (f i)) :
    Rule k d n m (fun Z x => ∑ i ∈ s, f i Z x) := by
  refine ⟨fun Z => ContDiff.sum fun i hi => (hf i hi).smooth Z,fun α => ?_⟩
  apply (Chain.sum s (fun i Z => derivs axis α (f i Z))
    (fun i hi => (hf i hi).jet α)).congr
  exact fun Z => congrFun (jet_sum s (fun i => f i Z) (fun i hi => (hf i hi).smooth Z) α)

theorem apply {A : Slice L → Domain → V →L[ℝ] W}
    (hA : Rule k d n m A) (hu : Rule k d' n' m' u) :
    Rule k (d+d') (n+n') (m+m') (fun Z x => A Z x (u Z x)) := by
  refine ⟨fun Z => (hA.smooth Z).clm_apply (hu.smooth Z),fun α => ?_⟩
  let f := fun β (Z : Slice L) (x : Domain) => Mixed.binomial α β •
    derivs axis β (A Z) x (derivs axis (α-β) (u Z) x)
  have he (β) (hβ : β ∈ subindices α) :
      Chain k (d+d'+degree α) (n+n') (m+m'+degree α) (f β) := by
    have hh := degree_split (Mixed.mem_subindices.mp hβ)
    exact (((hA.jet β).apply (hu.jet (α-β))).nsmul (Mixed.binomial α β)).mono
      (by omega) le_rfl (by omega)
  exact (Chain.sum _ f he).congr fun Z x => jet_apply (hA.smooth Z) (hu.smooth Z) α x

theorem space (hu : Rule k d n m u) (j : Fin 3) :
    Rule k (d+1) n (m+1) (fun Z x => fderiv ℝ (u Z) x (axis j)) := by
  refine ⟨fun Z => ((hu.smooth Z).fderiv_right
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const,fun α => ?_⟩
  simp_rw [jet_space (hu.smooth _) α j]
  have h := hu.jet (α + unitIndex j)
  rw [Weighted.degree_step] at h
  exact h.mono (by omega) le_rfl (by omega)

end Rule

theorem coefficient (hv : Rule k 0 1 1 (fun Z : Slice L => Z.V)) (hc : Coefficients L k)
    {A : E → V} (ha : ContDiffOn ℝ ∞ A Reduction.domain) :
    Rule k 0 0 0 (fun Z : Slice L => A ∘ Z.G) := by
  refine ⟨fun Z => smooth_coeff Z ha,fun α => ?_⟩
  suffices ∀ r, degree α ≤ r →
      Chain k (0 + degree α) 0 (0 + degree α) (fun Z : Slice L => derivs axis α (A ∘ Z.G)) from
    this _ le_rfl
  intro r
  induction r generalizing V α with
  | zero =>
    intro h
    rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
    simpa using hc _ A ha
  | succ r ih =>
    induction α using Mixed.index_induction with
    | base => exact fun _ => by simpa using hc _ A ha
    | step α i _ =>
      intro h
      rw [Weighted.degree_step] at h ⊢
      have hd := ha.fderiv_of_isOpen Reduction.domain_open (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
      let f (β : MultiIndex 3) (Z : Slice L) (x : Domain) := Mixed.binomial α β •
        derivs axis β (fderiv ℝ A ∘ Z.G) x (Reduction.row i.succ (derivs axis (α-β) Z.V x))
      have ht (β) (hβ : β ∈ subindices α) :
          Chain k (0 + (degree α + 1)) 0 (0 + (degree α + 1)) (f β) := by
        have hle := Mixed.mem_subindices.mp hβ
        have hb := (Weighted.degree_mono hle).trans (Nat.le_of_succ_le_succ h)
        have h₁ := ih hd β hb
        have h₂ := (hv.jet (α-β)).linear (Reduction.row i.succ)
        have he := degree_split hle
        exact ((h₁.apply h₂).nsmul (Mixed.binomial α β)).mono (by omega) (by omega) (by omega)
      refine (Chain.sum _ f ht).congr fun Z x => ?_
      rw [coeff_derivative Z ha]
      have he := jet_apply (smooth_coeff Z hd) ((Reduction.row i.succ).contDiff.comp Z.smoothV) α x
      exact he.trans (Finset.sum_congr rfl fun β _ => by
        rw [jet_linear Z.smoothV (Reduction.row i.succ)]; rfl)

/-- The normalized source with the state in both positions. -/
def source (Z : Slice L) : Domain → State :=
  rhs (fun _ => Z.G) (fun _ => Z.V) (fun _ => Z.V) 0

theorem source_rule (hv : Rule k 0 1 1 (fun Z : Slice L => Z.V)) (hc : Coefficients L k) :
    Rule (L := L) k 1 1 2 source := by
  have hb := ((coefficient hv hc Reduction.B_smooth).apply hv).apply hv
  have hp (i : Fin 3) := (coefficient hv hc (Reduction.P_smooth i)).apply (hv.space i)
  exact (hb.mono (d' := 1) (n' := 1) (m' := 2) (by norm_num) (by norm_num) le_rfl).sub
    (Rule.sum Finset.univ (fun j Z x => Reduction.P (Z.G x) j (fderiv ℝ Z.V x (axis j)))
      (fun i _ => hp i))

end Curvature.Einstein.Iteration.MixedBounds
