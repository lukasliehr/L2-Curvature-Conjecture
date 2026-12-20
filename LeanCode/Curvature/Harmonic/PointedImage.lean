import Curvature.Harmonic.PointedImage.Inverse

/-!
# An open Euclidean image of the pointed ball

Lemma 17.59 (`st:fd019-3:image`). Use the extended Riemannian distance
on the entire manifold. Finiteness for the two points in each use of
the error estimate follows by joining them through the base point.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {p : M} {U : Set M} {f : M → X} {ι e : ℝ}

namespace PointedImage

private theorem mem_self (q : M) {r : ℝ} (hr : 0 < r) : q ∈ hg.spatialBall q r := by
  letI : EMetricSpace M := hg.emetric
  change edist q q < ENNReal.ofReal r
  rw [edist_self]
  exact ENNReal.ofReal_pos.mpr hr

private theorem pair_finite {q q' : M} (hq : q ∈ closedBall hg p 8)
    (hq' : q' ∈ closedBall hg p 8) : hg.edist q q' ≠ ⊤ := by
  letI : EMetricSpace M := hg.emetric
  have hd : hg.edist q q' ≤ hg.edist q p + hg.edist p q' := edist_triangle q p q'
  rw [hg.edist_comm q p] at hd
  exact (hd.trans_lt (ENNReal.add_lt_top.mpr ⟨hq.2.trans_lt ENNReal.ofReal_lt_top,
    hq'.2.trans_lt ENNReal.ofReal_lt_top⟩)).ne

/-- Coincident images place both points in one injectivity ball. -/
theorem injective (hι : 0 < ι)
    (hi : ∀ q ∈ closedBall hg p 8, InjOn f (hg.spatialBall q ι))
    (he₀ : 0 ≤ e) (he : e < ι)
    (herr : ∀ q ∈ closedBall hg p 8, ∀ q' ∈ closedBall hg p 8,
      |(hg.edist q q').toReal - dist (f q) (f q')| ≤ e) :
    InjOn f (closedBall hg p 8) := by
  intro q hq q' hq' heq
  have hd := (abs_le.mp (herr q hq q' hq')).2
  rw [heq,dist_self,sub_zero] at hd
  have hq'' : q' ∈ hg.spatialBall q ι :=
    ((ENNReal.le_ofReal_iff_toReal_le (pair_finite hg hq hq') he₀).mpr hd).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hι).mpr he)
  exact hi q hq (mem_self hg q hι) hq'' heq

/-- The compact image of the full closed ball contains the closure of
the open image. Any preimage of a point of the radius-seven ball is
strictly interior by the distance error at the base point. -/
theorem covers (hk : IsCompact (closedBall hg p 8))
    (hf : ContinuousOn f (closedBall hg p 8)) (hp : f p = 0)
    (ho : IsOpen (f '' hg.spatialBall p 8)) (he : e < 1/4)
    (herr : ∀ q ∈ closedBall hg p 8, ∀ q' ∈ closedBall hg p 8,
      |(hg.edist q q').toReal - dist (f q) (f q')| ≤ e) :
    ball (0 : X) 7 ⊆ f '' hg.spatialBall p 8 := by
  have hw : hg.spatialBall p 8 ⊆ closedBall hg p 8 :=
    fun _ hx => ⟨by norm_num,le_of_lt hx⟩
  have h₀ : p ∈ hg.spatialBall p 8 := mem_self hg p (by norm_num)
  have hc : closure (f '' hg.spatialBall p 8) ⊆ f '' closedBall hg p 8 :=
    closure_minimal (image_mono hw) (hk.image_of_continuousOn hf).isClosed
  apply (convex_ball (0:X) 7).isPreconnected.subset_of_closure_inter_subset ho
    ⟨0,mem_ball_self (by norm_num),p,h₀,hp⟩
  rintro y ⟨hy,hy'⟩
  obtain ⟨q,hq,rfl⟩ := hc hy
  refine ⟨q,?_,rfl⟩
  apply (ENNReal.lt_ofReal_iff_toReal_lt (pair_finite hg (hw h₀) hq)).mpr
  have hd := (abs_le.mp (herr p (hw h₀) q hq)).2
  rw [hp,dist_comm] at hd
  linarith [mem_ball.mp hy']

end PointedImage

/-- The chart's source, target and forward representative are the
prescribed restriction. In particular no extension of f as a smooth
map beyond U and no connectedness of M are required. -/
theorem pointed_image (hk : IsCompact (closedBall hg p 8)) (ho : IsOpen U)
    (hu : closedBall hg p 8 ⊆ U) (hf : ContMDiffOn I I ∞ f U) (hp : f p = 0)
    (hd : ∀ q ∈ hg.spatialBall p 8, (mfderiv I I f q).IsInvertible)
    (hι : 0 < ι) (hi : ∀ q ∈ closedBall hg p 8,
      hg.spatialBall q ι ⊆ U ∧ InjOn f (hg.spatialBall q ι))
    (he : 0 ≤ e) (he' : e < min ι (1/4))
    (herr : ∀ q ∈ closedBall hg p 8, ∀ q' ∈ closedBall hg p 8,
      |(hg.edist q q').toReal - dist (f q) (f q')| ≤ e) :
    ∃ χ : OpenPartialHomeomorph M X, χ ∈ maximalAtlas I ∞ M ∧
      χ.source = hg.spatialBall p 8 ∩ f ⁻¹' ball 0 7 ∧ χ.target = ball 0 7 ∧
      EqOn χ f χ.source := by
  letI : Nonempty M := ⟨p⟩
  have hw : hg.spatialBall p 8 ⊆ closedBall hg p 8 :=
    fun _ hx => ⟨by norm_num,le_of_lt hx⟩
  have hs : ContMDiffOn I I ∞ f (hg.spatialBall p 8) :=
    fun q hq => (hf.contMDiffAt (ho.mem_nhds (hu (hw hq)))).contMDiffWithinAt
  have hi' := PointedImage.injective hg hι (fun q hq => (hi q hq).2) he
    (lt_min_iff.mp he').1 herr
  have ht := PointedImage.open_image (hg.isOpen_spatialBall p 8) hs hd
  have hc := PointedImage.covers hg hk (hf.continuousOn.mono hu) hp ht (lt_min_iff.mp he').2 herr
  have hv := hs.continuousOn.isOpen_inter_preimage (hg.isOpen_spatialBall p 8)
    (isOpen_ball (x := (0 : X)) (ε := 7))
  refine PointedImage.chart_of_bijOn hv isOpen_ball (hs.mono inter_subset_left)
    (fun q hq => hd q hq.1) ⟨fun _ h => h.2,hi'.mono (inter_subset_left.trans hw),?_⟩
  intro y hy
  obtain ⟨q,hq,rfl⟩ := hc hy
  exact ⟨q,⟨hq,hy⟩,rfl⟩

end Curvature.Harmonic
