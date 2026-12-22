import Curvature.Optical.Bootstrap.Frame.Constant
import Curvature.Optical.Bootstrap.Prefix.Cap
import Curvature.Optical.Massive.Multiplier.Sobolev

/-!
# Scalarization at the initial plane

The graph on the constant cap extension uses exactly the same
operator, measure and orthonormal slots as the input graph. There
is no integrability assumption on a tensor before its half-order
bound is invoked.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Sharp.Frame (Leaf frameLength frameFactor frameFactor_pos)
open Sharp.PlaneSobolev (C C_pos half_range)
open Heat.Plane (Comparable)
open Sobolev (axis Hs)

variable {K₀ η M K : ℝ} {a b : ℝ≥0∞} {r q : ℕ}

open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem same_graph (L : Leaf K₀ a) (R : Leaf K b) (hg : L.P.g = R.P.g) (he : L.e = R.e)
    (F : X → Tensor X r q) (s : ℝ) :
    Planar.fractional L s F = Planar.fractional R s F := by
  rcases L with ⟨⟨_,g,_,_,_⟩,e,_,_,_⟩
  rcases R with ⟨⟨_,g',_,_,_⟩,e',_,_,_⟩
  change g = g' at hg
  change e = e' at he
  subst g' e'
  rfl

theorem scalarization (L : Leaf K) (F : Field q)
    (h : Planar.fractional L (1/2) F ≤ ENNReal.ofReal M) :
    let N := frameFactor K (0+q) (1/2) * M
    eLpNorm (L.list F) 2 volume ≤ ENNReal.ofReal N ∧
    eLpNorm (L.list F) 4 volume ≤ ENNReal.ofReal (C (1/2) * N) := by
  have hm : MemLp (L.list F) 2 L.P.μ := by
    by_contra hn
    rw [Planar.fractional_outside _ _ _ hn] at h
    exact ENNReal.ofReal_lt_top.not_ge h
  rw [Planar.fractional,dif_pos hm] at h
  have hb := (L.fractional_read (0+q) half_range (hm.toLp _)).trans (mul_le_mul_right h _)
  rw [← ENNReal.ofReal_mul (frameFactor_pos L.P.pos _ half_range).le] at hb
  obtain ⟨v,hv,hn⟩ := Massive.Multiplier.real_member hb ENNReal.ofReal_lt_top
  refine endpoints (u := v) ?_ hn
  rw [hv]
  exact (L.read_ae _ _).trans (L.P.ae_iff.mp hm.coeFn_toLp)

namespace Root

variable (P : Comparable K₀)

def readFactor (K₀ : ℝ) (q : ℕ) := frameFactor (cost K₀) (0+q) (1/2) * K₀

theorem readFactor_pos (h₀ : 0 < K₀) (q : ℕ) : 0 < readFactor K₀ q :=
  mul_pos (frameFactor_pos (h₀.trans_le (le_cost K₀)) _ half_range) h₀

def areaCost (K₀ : ℝ) (q : ℕ) :=
  √K₀ * readFactor K₀ q + K₀^(1/(4:ℝ)) * (C (1/2) * readFactor K₀ q)

theorem areaCost_pos (h₀ : 0 < K₀) (q : ℕ) : 0 < areaCost K₀ q := by
  have hf := readFactor_pos h₀ q
  have hc := C_pos half_range
  unfold areaCost
  positivity

theorem field_bound (hη : η ∈ Icc 0 1) (h : coordinate P ≤ ENNReal.ofReal (K₀*η))
    (F : Field q) (hf : CapFields.half P F ≤ ENNReal.ofReal (K₀*η)) :
    let f := fun y => Tensor.metricNorm (P.riemannian.flat y) (F y)
    eLpNorm f 2 P.μ + eLpNorm f 4 P.μ ≤ ENNReal.ofReal (areaCost K₀ q * η) := by
  let L := (constant P hη h).initialLeaf
  have he : CapFields.half P F = Planar.fractional L (1/2) F :=
    same_graph (leaf P) L rfl rfl F _
  rw [he] at hf
  obtain ⟨h₂,h₄⟩ := scalarization L F hf
  have hh (x : X) : Tensor.metricNorm (P.riemannian.flat x) (F x) = ‖L.list F x‖ :=
    L.length_eq _ _
  dsimp only
  simp_rw [hh]
  rw [eLpNorm_norm,eLpNorm_norm]
  have h₂' := (Sharp.Frame.leaf_two P (L.list F)).1.trans (mul_le_mul_right h₂ _)
  have h₄' := (Sharp.Frame.leaf_norm P (L.list F) 4).1.trans (mul_le_mul_right h₄ _)
  rw [ENNReal.toReal_ofNat] at h₄'
  refine (add_le_add h₂' h₄').trans_eq ?_
  have hp := P.pos
  have hc := C_pos half_range
  have hq := frameFactor_pos (hp.trans_le (le_cost K₀)) (0+q) half_range
  have hn := hη.1
  unfold areaCost readFactor
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Root
end Curvature.Optical.Bootstrap
