import Curvature.WaveAtlas.Cover.End
import Curvature.WaveAtlas.Spatial

/-!
# Original and restricted charts have identical component germs

For `st:fd203-3:restricted`, work with equality on the actual
sources. On the coordinate overlap this gives identity transition,
hence equality of both component arrays and their spatial gradients.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X metricMatrix)
open Weighted (exterior unweightedNorm)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {r R H : ℝ} {N N₁ : ℕ}
    {L : Layout Y r R N} {E : Layout Y r H N₁}
    {c d : OpenPartialHomeomorph Y X}

structure Restriction (c d : OpenPartialHomeomorph Y X) : Prop where
  inside : c.source ⊆ d.source
  same : EqOn c d c.source
  atlas : c ∈ maximalAtlas S ∞ Y
  larger : d ∈ maximalAtlas S ∞ Y

namespace Restriction

variable (h : Restriction c d) (k : BilinearField S Y)
include h

omit [IsManifold S ∞ Y] in
theorem inverse : EqOn c.symm d.symm c.target := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := c.surjOn hx
  rw [c.left_inv hp,h.same hp,d.left_inv (h.inside hp)]

omit [IsManifold S ∞ Y] in
theorem matrix : EqOn (metricMatrix c k) (metricMatrix d k) c.target := by
  intro x hx
  have he : d ∘ c.symm =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_target.eventually_mem hx] with y hy
    rw [Function.comp_apply,← h.same (c.map_target hy),c.right_inv hy]
    rfl
  have hd : fderiv ℝ (d ∘ c.symm) x = ContinuousLinearMap.id ℝ X := by
    rw [he.fderiv_eq,fderiv_id]
  obtain ⟨p,hp,rfl⟩ := c.surjOn hx
  ext i j
  rw [metricMatrix,metricMatrix,Matrix.of_apply,Matrix.of_apply,
    Curvature.Atlas.coefficients_transition h.atlas hp h.larger (h.inside hp),hd,h.same hp]
  rfl

omit [IsManifold S ∞ Y] in
theorem values : EqOn (array c k) (array d k) c.target := by
  intro x hx
  rw [array,array,h.matrix k hx]

omit [IsManifold S ∞ Y] in
theorem differences : EqOn (deviation c k) (deviation d k) c.target := by
  intro x hx
  rw [deviation,deviation,Weighted.ExteriorMetric.deviation,Weighted.ExteriorMetric.deviation,
    h.matrix k hx]

omit [IsManifold S ∞ Y] in
theorem gradients : EqOn (derivative c k) (derivative d k) c.target := by
  intro x hx
  unfold derivative Sobolev.classicalGradient
  rw [((h.values k).eventuallyEq_of_mem (c.open_target.mem_nhds hx)).fderiv_eq]

end Restriction

omit [IsManifold S ∞ Y] in
theorem Enlargement.end_restriction (h : Enlargement L E) : Restriction E.Φ L.Φ :=
  ⟨fun _ hx => (h.source.le hx).1,h.same,E.end_atlas,L.end_atlas⟩

theorem Enlargement.core_restriction (h : Enlargement L E) (i : Fin N₁) :
    ∃ j, Restriction (E.φ i) (L.chart j) := by
  rcases h.member i with ⟨j,hj⟩|⟨p,_,hp⟩
  · exact ⟨.inl j,hj.source_eq.le,hj.eqOn,E.core_atlas i,L.core_atlas j⟩
  · exact ⟨.inr p,hp.source_eq.le,hp.eqOn,E.core_atlas i,L.translated_atlas p⟩

omit [IsManifold S ∞ Y] in
theorem gradient_deviation (c : OpenPartialHomeomorph Y X) (k : BilinearField S Y) :
    Sobolev.classicalGradient (deviation c k) = derivative c k := by
  let e : EndChart.Array := WithLp.toLp 2 fun ij => if ij.1 = ij.2 then 1 else 0
  have he : deviation c k = fun x => array c k x - e := rfl
  rw [he,Spatial.gradient_const]
  rfl

omit [IsManifold S ∞ Y] in
theorem higher_translate {U V : Weighted.Region} {p : X}
    (g k : BilinearField S Y)
    (hg : ContDiffOn ℝ ∞ (derivative d g) V)
    (hk : ContDiffOn ℝ ∞ (array d k) V)
    (hp : MapsTo (fun x => x+p) U V)
    (hd : ∀ x ∈ U, derivative c g x = derivative d g (x+p))
    (ha : ∀ x ∈ U, array c k x = array d k (x+p)) (j : ℕ) :
    higherSize U c g k j ≤ higherSize V d g k j :=
  add_le_add (Spatial.translate hg hp hd j) (Spatial.translate hk hp ha j)

end Curvature.WaveAtlas
