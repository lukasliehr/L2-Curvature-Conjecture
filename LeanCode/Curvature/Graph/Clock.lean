import Curvature.Graph.Clock.Inverse
import Curvature.Graph.Clock.Spacelike

/-!
# The clock of an ordered family of spacelike graphs

Lemma `st:fd030-3:clock`. On the open image of the family,
the inverse time is smooth. Its gradient is past timelike for
the time orientation determined by the positive lapse.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Clock

open NormalFoliation (Data time space)
open NormalFoliation.Data (timeField)

local notation "R" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {J I : Opens ℝ} {f : J × M → I}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)


namespace Ordered
variable (h : Ordered E f) (d : Data (E := E) I M)
include h

theorem gradient_formula (q : J × M) :
    let p := graphMap f q
    let w : TangentSpace A p := (0,spatialGradient d f q)
    Curvature.gradient A d.metric h.theta p = -(speed E f q)⁻¹ •
      (((d.lapseValue p)^2)⁻¹ • timeField E p + w) := by
  intro p w
  symm
  apply d.smooth.gradient_unique
  intro v
  let t := (v : ℝ × E).1
  let u : TangentSpace S q.2 := (v : ℝ × E).2
  let y : TangentSpace A p := (0,u)
  have he : v = t • timeField E p + y := NormalFoliation.split (v : ℝ × E)
  have ht : d.metric p (timeField E p) v = -(d.lapseValue p)^2 * t := by
    rw [d.metric_apply]
    change -(d.lapseValue p)^2 * 1 * t + d.h (f q) q.2 0 u = _
    rw [map_zero,zero_apply,add_zero,mul_one]
  have hw : d.metric p w v = slope E f q u := by
    rw [d.metric_apply]
    change -(d.lapseValue p)^2 * 0 * t + d.h (f q) q.2 (spatialGradient d f q) u = _
    rw [mul_zero,zero_mul,zero_add,h.spatial_pairing]
  have hy : mvfderiv A h.theta p v =
      t * (speed E f q)⁻¹ + -slope E f q u / speed E f q := by
    rw [he,map_add,map_smul,smul_eq_mul]
    exact congrArg₂ (· + ·) (congrArg (t * ·) (h.theta_time q)) (h.theta_space q u)
  rw [map_smul (d.metric p),smul_apply,smul_eq_mul,map_add,add_apply,
    map_smul (d.metric p),smul_apply,smul_eq_mul,ht,hw,hy]
  have hn := d.lapse_pos p
  have hs := h.positive q
  field_simp
  ring

theorem square (q : J × M) :
    let u := spatialGradient d f q
    clockSquare A d.metric h.theta (graphMap f q) =
      (-((d.lapseValue (graphMap f q))^2)⁻¹ + d.h (f q) q.2 u u) / (speed E f q)^2 := by
  intro u
  rw [clockSquare,d.smooth.gradient_pairing,h.gradient_formula d q,map_smul,smul_eq_mul,
    map_add,map_smul,smul_eq_mul,h.theta_time,h.theta_space,h.spatial_pairing]
  dsimp only [u]
  simp only [div_eq_mul_inv]
  ring

theorem future_pairing (q : J × M) :
    d.metric (graphMap f q) (Curvature.gradient A d.metric h.theta (graphMap f q))
      (d.T (graphMap f q)) =
    (d.lapseValue (graphMap f q))⁻¹ * (speed E f q)⁻¹ := by
  rw [d.smooth.gradient_pairing,Data.T,map_smul,smul_eq_mul,h.theta_time]

theorem past (hs : Spacelike d f) (p : I × M) (hp : p ∈ range (graphMap f)) :
    clockSquare A d.metric h.theta p < 0 ∧
    0 < d.metric p (Curvature.gradient A d.metric h.theta p) (d.T p) ∧
    d.orientation.future p (-Curvature.gradient A d.metric h.theta p) := by
  obtain ⟨q,rfl⟩ := hp
  have ht : clockSquare A d.metric h.theta (graphMap f q) < 0 := by
    rw [h.square d q]
    exact div_neg_of_neg_of_pos (by
      rw [add_comm,← sub_eq_add_neg]
      exact sub_neg.mpr (h.spatial_bound d hs q))
      (sq_pos_of_pos (h.positive q))
  refine ⟨ht,?_,?_,?_⟩
  · rw [h.future_pairing]
    exact mul_pos (inv_pos.mpr (d.lapse_pos _)) (inv_pos.mpr (h.positive q))
  · rw [Timelike,map_neg (d.metric _),neg_apply,map_neg,neg_neg]
    exact ht
  · rw [map_neg,neg_apply,d.smooth.gradient_pairing,h.theta_time]
    exact neg_neg_of_pos (inv_pos.mpr (h.positive q))

end Ordered
end Curvature.Graph.Clock
