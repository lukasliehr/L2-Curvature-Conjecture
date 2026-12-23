import Curvature.NormalRecord.Basic
import Curvature.Recovery.Setting.Potential

/-!
# The normalized potential of the record

For `st:fd180-1:normal-record`. The bound of the source quantity gives the smooth normalized
potential B of (N4) on every positive prefix. The prefix with the final time S is the whole slab:
the identity into the cut has smooth chart extensions, so the potential is defined and smooth on
the closed slab. It is unique, and its restrictions are the potentials in the source test.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalRecord

open Harmonic (X)
open Initial.Annulus (Parameters)
open Strategy (Pair Slab WeakPoisson pairing)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

section Lift

variable (S : Slab.{u})

/-- The identity as a map into the cut at the final time. -/
def lift (p : S.M) : (S.restrict S.positive le_rfl).M := ⟨p,S.maximal.values p⟩

theorem inc_lift (p : S.M) : S.inc S.positive le_rfl (lift S p) = p := rfl

theorem lift_extensions : HasChartExtensions A₄ A₄ (lift S) := by
  intro p a b ha hb
  obtain ⟨f,U,hU,hm,hf,h⟩ := (S.cutting S.positive le_rfl).forward (lift S p) b a hb ha
  exact ⟨f,U,⟨hU,hm,hf,fun z hz hu => (h (lift S z) hz hu).1,fun z hz hu => (h (lift S z) hz hu).2⟩⟩

variable {S}

/-- A smooth potential of the prefix with the final time S is a smooth potential of the slab. -/
theorem lift_potential {B : Fin 3 × Pair → (S.restrict S.positive le_rfl).M → ℝ}
    (hB : (S.restrict S.positive le_rfl).SmoothPotential B) :
    S.SmoothPotential fun a => B a ∘ lift S := by
  refine ⟨fun r _ a => ?_,fun a => (hB.smooth a).comp (lift_extensions S)⟩
  let u : (S.restrict S.positive le_rfl).J := ⟨r.val,r.property⟩
  let e := S.leaf S.positive le_rfl u
  have hF (v : (S.restrict S.positive le_rfl).Leaf u → ℝ) :
      pairing (S.riemannian r) (fun z => S.curlA a z.val) (v ∘ e.symm) =
        pairing ((S.restrict S.positive le_rfl).riemannian u)
          (fun z => (S.restrict S.positive le_rfl).curlA a z.val) v := by
    refine ((S.leaf_volume S.positive le_rfl u).integral_comp e.toHomeomorph.measurableEmbedding
      fun z => S.curlA a z.val * v (e.symm z)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change S.curlA a (e z).val * v (e.symm (e z)) = _
    rw [e.symm_apply_apply,S.restrict_curlA S.positive le_rfl]
    rfl
  have h := (hB.potential u u.property a).pull e.symm (S.riemannian r)
    ((S.restrict S.positive le_rfl).riemannian u)
    (IsometricPullback.symm e (S.leaf_metric S.positive le_rfl u)) hF
  have he : (fun z : (S.restrict S.positive le_rfl).Leaf u => B a z.val) ∘ e.symm =
      fun z : S.Leaf r => (B a ∘ lift S) z.val := funext fun z => congrArg (B a)
    (S.inc_injective S.positive le_rfl ((S.inc_leaf S.positive le_rfl u (e.symm z)).trans
      (congrArg Subtype.val (e.apply_symm_apply z))))
  rwa [he] at h

/-- The smooth potential restricts to the prefixes. -/
theorem restrict_potential {B : Fin 3 × Pair → S.M → ℝ} (hB : S.SmoothPotential B) {s : ℝ}
    (h₀ : 0 < s) (hs : s ≤ S.τ) :
    (S.restrict h₀ hs).SmoothPotential fun a => B a ∘ S.inc h₀ hs :=
  ⟨(hB.potential.restrict h₀ hs).mono (Icc_subset_Icc_right hs),
    fun a => Slab.scalar_inc h₀ hs (hB.smooth a)⟩

end Lift

namespace Record

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

theorem exists_potential : ∃ B, N.datum.R.S.SmoothPotential B := by
  obtain ⟨B,hB,-⟩ := N.datum.bootstrap.potential N.length.1 le_rfl
  exact ⟨_,lift_potential hB⟩

/-- The smooth normalized potential `B = (B_l)` of (N4) on the closed slab, with its independent
entries. -/
def B : Fin 3 × Pair → N.datum.R.S.M → ℝ := N.exists_potential.choose

theorem potential : N.datum.R.S.SmoothPotential N.B := N.exists_potential.choose_spec

theorem potential_unique {B : Fin 3 × Pair → N.datum.R.S.M → ℝ}
    (h : N.datum.R.S.SmoothPotential B) : B = N.B := h.unique N.potential

/-- On every closed leaf the entries of B are in `L⁶(dμ_t)` with differentials in `L²(dμ_t)`, they
solve `-Δ B_l = (curl A)_l` in the sense of compactly supported tests and pointwise, and they are
the only solutions in this class. -/
theorem potential_leaf (r : N.datum.R.S.J) (a : Fin 3 × Pair) :
    let S := N.datum.R.S
    let b : S.Leaf r → ℝ := fun z => N.B a z.val
    MemLp b 6 (S.μ r) ∧ MemLp (Green.covectorLength (S.h r) (mvfderiv S₃ b)) 2 (S.μ r) ∧
    (∀ φ : S.Leaf r → ℝ, ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
      ∫ z, Green.pair (S.h r) (mvfderiv S₃ b) (mvfderiv S₃ φ) z ∂S.μ r =
        ∫ z, S.curlA a z.val * φ z ∂S.μ r) ∧
    (∀ z, -Harmonic.laplacian (S.riemannian r) b z = S.curlA a z.val) ∧
    ∀ w, WeakPoisson (S.riemannian r) (pairing (S.riemannian r) fun z => S.curlA a z.val) w →
      w =ᵐ[S.μ r] b := by
  intro S b
  have hj : ContMDiff S₃ A₄ ∞ (S.j r) := S.maximal.slab.smooth r
  have hb : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ b :=
    (Coarea.scalar_contMDiff (N.potential.smooth a)).comp hj
  have hc : Continuous fun z : S.Leaf r => S.curlA a z.val :=
    ((Coarea.scalar_contMDiff (S.curlA_smooth a)).comp hj).continuous
  have h := N.potential.potential r r.property a
  obtain ⟨h₁,h₂,h₃⟩ := (Recovery.weakPoisson_iff (S.riemannian r) hb).mp h.solution
  exact ⟨h₁,h₂,h₃,((Recovery.weakPoisson_pointwise (S.riemannian r) hb hc).mp h.solution).2.2,
    h.unique⟩

variable {s : ℝ} (h₀ : 0 < s) (hs : s ≤ N.S)

/-- The source test (F) of the bootstrap on a prefix is the norm of `∂(□B)` for the restriction of
B, and it is at most `M³ε²`. -/
theorem source_le : let S := N.datum.R.S.restrict h₀ hs
    S.SmoothPotential (fun a => N.B a ∘ N.datum.R.S.inc h₀ hs) ∧
    N.datum.R.Φ h₀ hs none = eLpNorm (S.len (S.grad fun a =>
      S.setting.box (N.B a ∘ N.datum.R.S.inc h₀ hs))) 2 S.dM ∧
    N.datum.R.Φ h₀ hs none ≤ ENNReal.ofReal (μ.M ^ 3 * ε ^ 2) :=
  ⟨restrict_potential N.potential h₀ hs,
    Slab.sourceNorm_eq (restrict_potential N.potential h₀ hs),
    N.datum.bootstrap s h₀ hs none (by decide)⟩

end Record

end Curvature.NormalRecord
