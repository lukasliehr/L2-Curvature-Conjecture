import Curvature.Optical.NormalizedPhase.Velocity
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniqueness of normalized phases

Lemma `st:fd119-1:uniqueness`. The difference of two phases at fixed angles is constant along
the flow of `n(∇U₁+∇U₂)/(|∇U₁|+|∇U₂|)`, and the slice maps of this flow are surjective.
The two angles may differ, which contains the statement for antipodal seeds.
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
open scoped RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space planeAt)
open NormalData (Event Family Model)
open Chart (Form Lin)

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I}

section Triangle

variable {p : Event} (hp : p ∈ P.slab)
include hp

theorem Product.pair_le (u v : Space) : |P.h p u v| ≤ P.length p u * P.length p v := by
  have h := covector_le (P.h_invertible hp) (P.h_symm hp) (P.h_pos hp) (P.h p u) v
  have he : covectorNorm (P.h p) (P.h p u) = P.length p u := by
    rw [covectorNorm,(P.h_invertible hp).inverse_apply_self]
    rfl
  rwa [he] at h

theorem Product.length_sq (u : Space) : P.length p u^2 = P.h p u u := Real.sq_sqrt (P.h_nonneg hp u)

theorem Product.sum_le (u v : Space) :
    P.h p (u+v) (u+v) ≤ (P.length p u + P.length p v)^2 := by
  have h := (abs_le.mp (P.pair_le hp u v)).2
  have hu := P.length_sq hp u
  have hv := P.length_sq hp v
  simp only [map_add,add_apply]
  rw [P.h_symm hp v u]
  nlinarith

end Triangle

namespace Phase

variable {U₁ U₂ : Family} (h₁ : Phase P U₁) (h₂ : Phase P U₂) (θ₁ θ₂ : Sphere)

/-- The common velocity of two phases. -/
def middle (P : Product τ m I) (U₁ U₂ : Family) (θ₁ θ₂ : Sphere) (p : Event) : Space :=
  (P.n p * (P.length p (P.grad U₁ p θ₁) + P.length p (P.grad U₂ p θ₂))⁻¹) •
    (P.grad U₁ p θ₁ + P.grad U₂ p θ₂)

include h₁ h₂

theorem smooth_middle : Slab.Smooth I (middle P U₁ U₂ θ₁ θ₂) := by
  have hg {U : Family} (h : Phase P U) (θ : Sphere) :
      Slab.Smooth I (fun p => (Symbol.len (P.symbol U θ p),P.grad U p θ)) :=
    smooth_postcomp (a := fun z => (Symbol.len z,z.1.inverse z.2)) (h.smooth_symbol θ)
      Symbol.good_open (fun p hp => h.symbol_good θ hp)
      (Symbol.len_smooth.prodMk (Symbol.raise_smooth.mono inter_subset_left))
  let D : Set (ℝ × (ℝ × Space) × (ℝ × Space)) := {z | z.2.1.1 + z.2.2.1 ≠ 0}
  have hD : IsOpen D := by
    have hc : Continuous fun z : ℝ × (ℝ × Space) × (ℝ × Space) => z.2.1.1 + z.2.2.1 := by fun_prop
    exact isOpen_ne.preimage hc
  have hs := smooth_postcomp (D := D)
    (a := fun z => (z.1 * (z.2.1.1 + z.2.2.1)⁻¹) • (z.2.1.2 + z.2.2.2))
    (smooth_pair P.smooth_n (smooth_pair (hg h₁ θ₁) (hg h₂ θ₂))) hD
    (fun p hp => (add_pos (Symbol.len_pos (h₁.symbol_good θ₁ hp))
      (Symbol.len_pos (h₂.symbol_good θ₂ hp))).ne')
    (by
      have hi : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × Space) × (ℝ × Space) =>
          (z.2.1.1 + z.2.2.1)⁻¹) D := by
        refine ContDiffOn.inv ?_ fun _ hz => hz
        fun_prop
      refine (contDiffOn_fst.mul hi).smul ?_
      fun_prop)
  intro z hz
  refine (hs z hz).congr ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [middle,length_symbol θ₁ hp,length_symbol θ₂ hp]

theorem middle_bound {p : Event} (hp : p ∈ P.slab) : ‖middle P U₁ U₂ θ₁ θ₂ p‖ ≤ 2 / √m := by
  refine norm_le_of_length hp ?_
  have hl := add_pos (h₁.length_pos hp θ₁) (h₂.length_pos hp θ₂)
  have hs := P.sum_le hp (P.grad U₁ p θ₁) (P.grad U₂ p θ₂)
  rw [middle,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc]
  have hc : 0 ≤ P.n p * (P.length p (P.grad U₁ p θ₁) + P.length p (P.grad U₂ p θ₂))⁻¹ *
      (P.n p * (P.length p (P.grad U₁ p θ₁) + P.length p (P.grad U₂ p θ₂))⁻¹) :=
    mul_self_nonneg _
  refine (mul_le_mul_of_nonneg_left hs hc).trans_eq ?_
  field_simp

/-- The difference of the phases is transported. -/
theorem middle_transport {p : Event} (hp : p ∈ P.slab) :
    P.dU U₁ p θ₁ (1,middle P U₁ U₂ θ₁ θ₂ p) = P.dU U₂ p θ₂ (1,middle P U₁ U₂ θ₁ θ₂ p) := by
  have hn := (P.n_pos hp).ne'
  have hl := add_pos (h₁.length_pos hp θ₁) (h₂.length_pos hp θ₂)
  have ht {U : Family} (h : Phase P U) (θ : Sphere) (v : Space) :
      P.dU U p θ (1,v) = -(P.n p * P.length p (P.grad U p θ)) + P.h p (P.grad U p θ) v := by
    have he : ((1:ℝ),v) = P.n p • P.T p + (0,v) := by
      simp [Product.T,hn]
    rw [he,map_add,map_smul,← h.TU_eq hp,h.equation p hp,h.grad_pair hp,smul_eq_mul]
    ring
  rw [ht h₁,ht h₂,middle]
  simp only [map_smul,map_add,smul_eq_mul]
  rw [← P.length_sq hp (P.grad U₁ p θ₁),← P.length_sq hp (P.grad U₂ p θ₂),
    P.h_symm hp (P.grad U₂ p θ₂)]
  field_simp
  ring

/-- Uniqueness at two fixed angles. -/
theorem unique_at (h0 : ∀ x, U₁ (0,x,θ₁) = U₂ (0,x,θ₂)) {p : Event} (hp : p ∈ P.slab) :
    U₁ (p.1,p.2,θ₁) = U₂ (p.1,p.2,θ₂) := by
  obtain ⟨F,G,hF⟩ := prefix_flow P.time.1 P.interval (smooth_middle h₁ h₂ θ₁ θ₂)
    (div_nonneg zero_le_two (Real.sqrt_nonneg m))
    fun t ht x => middle_bound h₁ h₂ θ₁ θ₂ (p := (t,x)) ⟨ht,mem_univ _⟩
  obtain ⟨t,x⟩ := p
  have ht : t ∈ I := hp.1
  have hz : (0:ℝ) ∈ I := Prefix.zero_mem P.time.1 P.interval
  let w : Event → ℝ := fun q => U₁ (q.1,q.2,θ₁) - U₂ (q.1,q.2,θ₂)
  have hd (y : Space) (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (fun s => w (s,F (s,y))) 0 I s := by
    have hq : (s,F (s,y)) ∈ P.slab := ⟨hs,mem_univ _⟩
    have h1 := hF.total hs y (h₁.has_dU hq θ₁).differentiableWithinAt
    have h2 := hF.total hs y (h₂.has_dU hq θ₂).differentiableWithinAt
    refine (h1.sub h2).congr_deriv ?_
    exact sub_eq_zero.mpr (middle_transport h₁ h₂ θ₁ θ₂ hq)
  have hc (y : Space) : w (t,F (t,y)) = 0 := by
    have hk := (convex_iff_ordConnected.mpr P.window.interval).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (f := fun s => w (s,F (s,y)))
      (fun s hs => (hd y s hs).differentiableWithinAt) (fun s hs => by
        have hf := (hd y s hs).hasFDerivWithinAt.fderivWithin
          (Time.uniqueDiff P.window.interval P.window.nontrivial s hs)
        rw [hf]
        ext
        simp) ht hz
    refine hk.trans ?_
    simp only [w,hF.initial,h0,sub_self]
  have he := hc (G (t,x))
  rw [hF.right t ht] at he
  exact sub_eq_zero.mp he

end Phase

/-- Lemma `st:fd119-1:uniqueness`. -/
theorem uniqueness {U₁ U₂ : Family} (h₁ : Phase P U₁) (h₂ : Phase P U₂)
    (h0 : ∀ x θ, U₁ (0,x,θ) = U₂ (0,x,θ)) :
    ∀ t ∈ I, ∀ x θ, U₁ (t,x,θ) = U₂ (t,x,θ) :=
  fun t ht x θ => Phase.unique_at h₁ h₂ θ θ (fun x => h0 x θ) (p := (t,x)) ⟨ht,mem_univ _⟩

/-- The phases with seeds `a₀(x,ω)` and `a₀(x,-ω)`. -/
theorem uniqueness_antipodal {U₁ U₂ : Family} (h₁ : Phase P U₁) (h₂ : Phase P U₂)
    {a₀ : Space × Sphere → ℝ} (h0 : ∀ x θ, U₁ (0,x,θ) = a₀ (x,θ))
    (h0' : ∀ x θ, U₂ (0,x,θ) = a₀ (x,-θ)) :
    ∀ t ∈ I, ∀ x θ, U₂ (t,x,θ) = U₁ (t,x,-θ) :=
  fun t ht x θ => Phase.unique_at h₂ h₁ θ (-θ) (fun x => (h0' x θ).trans (h0 x (-θ)).symm)
    (p := (t,x)) ⟨ht,mem_univ _⟩

end Curvature.Optical.NormalizedPhase
