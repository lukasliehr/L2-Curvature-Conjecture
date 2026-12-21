import Curvature.Wave.ReductionCoefficients.Spatial
import Curvature.Wave.ReductionCoefficients.Block
import Curvature.Einstein.Matrix

/-!
# Sharp compact coercivity constants

Lemma 18.11(4) (`st:wave:coefficients`). Use the least eigenvalue
with multiplicity and identify it with the minimum on the unit sphere.
The perturbation bound and the inverse coefficients use the Euclidean
operator norm throughout.
-/

open Filter Matrix Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.Wave.CoordinateMetric
open Symmetric

variable {d : ℕ}

def values (A : Mat d) : Set ℝ :=
  (fun v : Eucl d => v.ofLp ⬝ᵥ A *ᵥ v.ofLp) '' {v | ‖v‖ = 1}

def least (A : Mat d) := sInf (values A)

section Rayleigh

variable [NeZero d] {A B : Mat d}

theorem least_eigenvalue (hA : A.IsSymm) :
    IsLeast (values A) ((orderedSpectrum hA).value 0) := by
  let L := orderedSpectrum hA
  constructor
  · refine ⟨L.basis 0,L.basis.norm_eq_one 0,?_⟩
    change (L.basis 0).ofLp ⬝ᵥ A *ᵥ (L.basis 0).ofLp = L.value 0
    rw [L.eigen 0,dotProduct_smul,← inner_eq_dot,real_inner_self_eq_norm_sq,
      L.basis.norm_eq_one,one_pow,smul_eq_mul,mul_one]
  · rintro _ ⟨v,hv,rfl⟩
    change ‖v‖ = 1 at hv
    have h := L.lower 0 (x := v) (fun _ hl => (Fin.not_lt_zero _ hl).elim)
    rw [inner_eq_dot,Matrix.toLpLin_apply,hv,one_pow,mul_one] at h
    exact h

theorem least_eq (hA : A.IsSymm) : least A = (orderedSpectrum hA).value 0 :=
  (least_eigenvalue hA).csInf_eq

theorem least_attained (hA : A.IsSymm) : IsLeast (values A) (least A) := by
  rw [least_eq hA]
  exact least_eigenvalue hA

theorem least_bound (hA : A.IsSymm) (v : Eucl d) :
    least A * ‖v‖^2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  rw [least_eq hA]
  have h := (orderedSpectrum hA).lower 0 (x := v) (fun _ hl => (Fin.not_lt_zero _ hl).elim)
  rw [inner_eq_dot,Matrix.toLpLin_apply] at h
  exact h

theorem least_pos (hA : A.PosDef) : 0 < least A := by
  obtain ⟨x,hx,he⟩ := (least_attained (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)).1
  have hn : x.ofLp ≠ 0 := by
    intro h
    have he' : x = 0 := WithLp.ofLp_injective 2 h
    change ‖x‖ = 1 at hx
    simp [he'] at hx
  rw [← he]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hn

theorem least_perturbation (hA : A.IsSymm) (hB : B.IsSymm) :
    |least A - least B| ≤ ‖A - B‖ := by
  rw [least_eq hA,least_eq hB]
  exact (orderedSpectrum hA).perturbation (orderedSpectrum hB) 0

end Rayleigh

variable (M : CoordinateMetric d)

theorem inverse_continuous : ContinuousOn (fun p => (M.g p)⁻¹) M.domain.carrier :=
  (Einstein.matrix_inverse_smooth _).2.1.continuousOn.comp
    (M.domain.smooth_continuous M.smooth) fun p hp =>
      isUnit_iff_ne_zero.mp ((M.g p).isUnit_iff_isUnit_det.mp (M.lorentz p hp).unit)

theorem density_continuous : ContinuousOn (fun p => ρ (M.g p)) M.domain.carrier :=
  (continuous_id.matrix_det.comp_continuousOn (M.domain.smooth_continuous M.smooth)).abs.sqrt

theorem a_continuous : ContinuousOn (fun p => a (M.g p)) M.domain.carrier :=
  M.density_continuous.neg.mul
    ((continuous_id.matrix_elem 0 0).comp_continuousOn M.inverse_continuous)

theorem c_continuous : ContinuousOn (fun p => c (M.g p)) M.domain.carrier :=
  M.density_continuous.smul
    ((continuous_id.matrix_submatrix Fin.succ Fin.succ).comp_continuousOn M.inverse_continuous)

theorem least_continuous :
    ContinuousOn (fun p => least (c (M.g p))) M.domain.carrier := by
  letI : NeZero d := ⟨M.domain.positive.ne'⟩
  intro p hp
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousWithinAt_iff.mp (M.c_continuous p hp) ε hε
  refine ⟨δ,hd,fun q hq h => ?_⟩
  rw [Real.dist_eq]
  have hh := hδ hq h
  rw [dist_eq_norm] at hh
  exact (least_perturbation (c_symm (M.lorentz q hq)) (c_symm (M.lorentz p hp))).trans_lt hh

def lowerAt (p : Point d) := min 1 (min (a (M.g p)) (least (c (M.g p))))

def upperAt (p : Point d) := max 1 (max (a (M.g p)) ‖c (M.g p)‖)

def lam₀ (Q : Set (Point d)) := sInf (M.lowerAt '' Q)

def Λ₀ (Q : Set (Point d)) := sSup (M.upperAt '' Q)

/-- Both constants are attained, and work simultaneously for all
target dimensions. -/
theorem compact_coercivity {Q : Set (Point d)} (hQ : IsCompact Q) (hne : Q.Nonempty)
    (hsub : Q ⊆ M.domain.carrier) (hs : ∀ p ∈ Q, Spacelike (M.g p))
    (ht : ∀ p ∈ Q, Timelike (M.g p)) :
    IsLeast (M.lowerAt '' Q) (M.lam₀ Q) ∧ IsGreatest (M.upperAt '' Q) (M.Λ₀ Q) ∧
    0 < M.lam₀ Q ∧ ∀ p ∈ Q, ∀ m : ℕ, ∀ x : State d m,
      M.lam₀ Q * ‖x‖^2 ≤ ⟪x,block (M.g p) m x⟫ ∧
      ⟪x,block (M.g p) m x⟫ ≤ M.Λ₀ Q * ‖x‖^2 := by
  letI : NeZero d := ⟨M.domain.positive.ne'⟩
  have hl : IsCompact (M.lowerAt '' Q) := hQ.image_of_continuousOn
    ((continuousOn_const.inf (M.a_continuous.inf M.least_continuous)).mono hsub)
  have hu : IsCompact (M.upperAt '' Q) := hQ.image_of_continuousOn
    ((continuousOn_const.sup (M.a_continuous.sup M.c_continuous.norm)).mono hsub)
  have h₁ : IsLeast (M.lowerAt '' Q) (M.lam₀ Q) :=
    ⟨hl.sInf_mem (hne.image _),fun _ h => csInf_le hl.bddBelow h⟩
  have h₂ : IsGreatest (M.upperAt '' Q) (M.Λ₀ Q) :=
    ⟨hu.sSup_mem (hne.image _),fun _ h => le_csSup hu.bddAbove h⟩
  refine ⟨h₁,h₂,?_,fun p hp m x => ?_⟩
  · obtain ⟨p,hp,he⟩ := h₁.1
    rw [← he]
    have h := M.lorentz p (hsub hp)
    exact lt_min zero_lt_one (lt_min (a_pos h (hs p hp)) (least_pos (c_pos h (hs p hp) (ht p hp))))
  · have l := le_min_iff.mp (h₁.2 (mem_image_of_mem _ hp))
    have L := max_le_iff.mp (h₂.2 (mem_image_of_mem _ hp))
    obtain ⟨la,lc⟩ := le_min_iff.mp l.2
    obtain ⟨La,Lc⟩ := max_le_iff.mp L.2
    exact ⟨block_lower l.1 la (fun v => (mul_le_mul_of_nonneg_right lc (sq_nonneg ‖v‖)).trans
      (least_bound (c_symm (M.lorentz p (hsub hp))) v)) x,block_upper L.1 La Lc x⟩

end Curvature.Wave.CoordinateMetric
