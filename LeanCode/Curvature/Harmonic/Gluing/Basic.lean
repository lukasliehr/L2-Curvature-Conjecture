import Curvature.Harmonic.Approximation

/-!
# Glued coordinates and their comparison sets

Lemma 17.57 (`st:fd019-3:gluing`). The normalizing factor is formed
in the fixed Euclidean limit. Every test used on the n-th manifold is
independent of n. The origin adjustment uses the actual pointed centre.
-/

open Filter Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.EuclideanData

open Approximation
local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] {g : ∀ j, BilinearField I (M j)}
    {hg : ∀ j, IsRiemannian I (g j)} {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A)

def density (y : X) : ℝ := ∑ b, extend (D.h b).symm s D.ψ y

def theta (t : ℝ) : ℝ := t + 1 - Real.smoothTransition t

def chartTest (b : A) (z : X) : X :=
  (D.ψ z / theta (D.density (D.h b z))) • D.h b z

def raw (n : ℕ) (q : M (D.start+n)) : X := ∑ b, extend (D.χ b n) s (D.chartTest b) q

def glued (n : ℕ) (q : M (D.start+n)) := D.raw n q - D.raw n (p (D.start+n))

def patch (a : A) : Set X := ball 0 (3*s/2) ∩ D.h a ⁻¹' ball 0 9

def localMap (a : A) (n : ℕ) : X → X := D.glued n ∘ (D.χ a n).symm

@[simp] theorem glued_center (n : ℕ) : D.glued n (p (D.start+n)) = 0 := sub_self _

theorem small_source (b : A) : ball 0 s ⊆ (D.h b).source := by
  rw [D.source]
  exact ball_subset_ball (by linarith [D.positive])

theorem small_target (b : A) (n : ℕ) : ball 0 s ⊆ (D.χ b n).target := by
  rw [D.target]
  exact ball_subset_ball (by linarith [D.positive])

theorem patch_closure (a : A) : closure (D.patch a) ⊆ ball 0 (2*s) :=
  (closure_mono (inter_subset_left (s := ball 0 (3*s/2)))).trans
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith [D.positive])))

theorem patch_subset (a : A) : D.patch a ⊆ ball 0 (2*s) :=
  subset_closure.trans (D.patch_closure a)

theorem patch_open (a : A) : IsOpen (D.patch a) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hxs : x ∈ (D.h a).source := by rw [D.source]; exact D.patch_subset a hx
  exact inter_mem (isOpen_ball.mem_nhds hx.1) (((D.h a).continuousAt hxs).preimage_mem_nhds
    (isOpen_ball.mem_nhds hx.2))

theorem patch_zero : (0 : X) ∈ D.patch D.base := by
  rw [patch,mem_inter_iff,mem_preimage,D.origin]
  exact ⟨mem_ball_self (by linarith [D.positive]),mem_ball_self (by norm_num)⟩

end Curvature.Harmonic.EuclideanData
