import Curvature.Parabolic.Composition.GammaCompact
import Curvature.Parabolic.Composition.Compact.Identity
import Curvature.Sobolev.Product

/-!
# Compact approximation for the spatial substitution

Lemma 20.9. The approximations converge in both the order-four
and uniform norms. The limiting class is uniquely characterized
by evaluation at every point.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology ContDiff SchwartzMap
noncomputable section

namespace Curvature.Parabolic.Composition
open Sobolev (Domain axis directional coordinateDirections MultiIndex)

open Sobolev (Hs)
open Sobolev.Product (size H4 four_gt uniform)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false


section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def eval (x : X) : H4 E →L[ℝ] E :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (Hs.representativeMap four_gt)

theorem eval_apply (x : X) (q : H4 E) : eval x q = rep q x := rfl

theorem ext {q p : H4 E} (h : ∀ x, rep q x = rep p x) : q = p := by
  apply Hs.realPhysical_injective (by norm_num : (0:ℝ) ≤ 4)
  exact Lp.ext (((Hs.realRepresentative_ae four_gt q _).symm.trans
    (Eventually.of_forall h)).trans (Hs.realRepresentative_ae four_gt p _))

theorem sup_bound {q : H4 E} {ρ : ℝ} (h : ∀ x, ‖rep q x‖ ≤ ρ) : uniform q ≤ ρ :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr h

theorem bound_sup (q : H4 E) (x : X) : ‖rep q x‖ ≤ uniform q :=
  (Hs.representativeMap four_gt q).norm_coe_le_norm x

theorem approx (q : H4 E) :
    ∃ u : ℕ → 𝓢(X,E), (∀ n, HasCompactSupport (u n)) ∧
      Tendsto (fun n => Hs.ofRealSchwartz 4 (u n)) atTop (𝓝 q) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (Hs.dense_real_compact 4 q)
  choose u hu he using hz
  exact ⟨u,hu,by simpa only [he] using ht⟩

theorem eventually_bound {u : ℕ → 𝓢(X,E)} {q : H4 E}
    (hu : Tendsto (fun n => Hs.ofRealSchwartz 4 (u n)) atTop (𝓝 q))
    {ρ R : ℝ} (hρ : uniform q < ρ) (hR : ‖q‖ < R) :
    ∀ᶠ n in atTop, (∀ x, ‖u n x‖ ≤ ρ) ∧ size 4 (u n) ≤ R := by
  have hc : Continuous (uniform (E := E)) := (Hs.representativeMap four_gt).continuous.norm
  filter_upwards [((hc.tendsto q).comp hu).eventually (gt_mem_nhds hρ),
    hu.norm.eventually (gt_mem_nhds hR)] with n hn hm
  refine ⟨fun x => ?_,by simpa only [size,Nat.cast_ofNat] using le_of_lt hm⟩
  have hh := bound_sup (Hs.ofRealSchwartz 4 (u n)) x
  rw [Sobolev.Product.represent four_gt] at hh
  exact hh.trans (le_of_lt hn)

theorem dist_eq (u v : 𝓢(X,E)) :
    size 4 (u-v) = dist (Hs.ofRealSchwartz 4 u) (Hs.ofRealSchwartz 4 v) := by
  rw [size,Nat.cast_ofNat,map_sub,dist_eq_norm]

end General

structure Static (G : X × Z → ℝ) (y₀ y₁ : X) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  exterior : Exterior G y₀ y₁ r
  radius : 0 < r
  outside : r < ‖y₁-y₀‖

namespace Static
variable {G : X × Z → ℝ} {y₀ y₁ : X} {r : ℝ} (h : Static G y₀ y₁ r)

def compact (h : Static G y₀ y₁ r) (u : 𝓢(X,Z)) (hu : HasCompactSupport u) : H4 ℝ :=
  Hs.ofRealSchwartz 4 (Compact.apply G u h.smooth h.exterior hu)

theorem compact_value (u : 𝓢(X,Z)) (hu : HasCompactSupport u) (x : X) :
    rep (h.compact u hu) x = G (x,u x) - G (y₁,0) := by
  rw [compact,Sobolev.Product.represent four_gt,Compact.apply_eq]

theorem limit_value {v : ℕ → 𝓢(X,Z)} (hv : ∀ n, HasCompactSupport (v n)) {q : H4 Z}
    (ht : Tendsto (fun n => Hs.ofRealSchwartz 4 (v n)) atTop (𝓝 q))
    {f : H4 ℝ} (hf : Tendsto (fun n => h.compact (v n) (hv n)) atTop (𝓝 f)) (x : X) :
    rep f x = G (x,rep q x) - G (y₁,0) := by
  have hh := ((eval x).continuous.tendsto f).comp hf
  have he := ((h.smooth.continuous.tendsto (x,rep q x)).comp
    ((tendsto_const_nhds (x := x)).prodMk_nhds (Sobolev.Product.point_limit ht x))).sub_const (G (y₁,0))
  exact tendsto_nhds_unique hh (he.congr' (.of_forall fun n => (h.compact_value _ _ _).symm))

end Static
end Curvature.Parabolic.Composition
