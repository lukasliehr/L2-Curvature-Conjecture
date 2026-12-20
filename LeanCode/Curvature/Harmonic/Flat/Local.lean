import Curvature.Harmonic.Flat.Local.Affine

/-!
# Local distance maps on Euclidean domains

The local rigidity step of `sc:harmonic:flat-development`. Chartwise
affine uniqueness propagates agreement across a connected domain.
For the sharp Lipschitz estimate we use continuous induction along
a segment, with the triangle inequality at each extension step.
-/

open Filter Metric Set
open scoped Topology
noncomputable section

namespace Curvature.Harmonic.Flat

variable {Y Z W : Type*} [MetricSpace Y] [MetricSpace Z] [MetricSpace W]

section Distance

variable {f : Y → Z} {g : Z → W} {s s' : Set Y} {t : Set Z}

theorem DistOn.mono (hf : DistOn f s) (h : s' ⊆ s) : DistOn f s' :=
  fun x hx y hy => hf x (h hx) y (h hy)

theorem DistOn.comp (hg : DistOn g t) (hf : DistOn f s) (h : MapsTo f s t) :
    DistOn (g ∘ f) s :=
  fun x hx y hy => (hg (f x) (h hx) (f y) (h hy)).trans (hf x hx y hy)

theorem DistOn.injOn (hf : DistOn f s) : InjOn f s := by
  intro x hx y hy he
  rw [← dist_eq_zero, ← hf x hx y hy, he, dist_self]

theorem DistOn.lipschitzOnWith (hf : DistOn f s) : LipschitzOnWith 1 f s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy => by simp [hf x hx y hy]

end Distance

variable {f g : X → Y} {s t : Set X} {x y : X}

theorem DistOn.toLocal (hf : DistOn f s) (hs : IsOpen s) : Local f s := by
  intro x hx
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  exact ⟨r, hr, h, hf.mono h⟩

theorem Local.mono (hf : Local f s) (ht : IsOpen t) (h : t ⊆ s) : Local f t := by
  intro x hx
  obtain ⟨r, hr, _, hfr⟩ := hf x (h hx)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ht.mem_nhds hx) (ball_mem_nhds x hr))
  exact ⟨δ, hδ, hsub.trans inter_subset_left, hfr.mono (hsub.trans inter_subset_right)⟩

theorem Local.continuousAt (hf : Local f s) (hx : x ∈ s) : ContinuousAt f x := by
  obtain ⟨r, hr, _, hd⟩ := hf x hx
  exact hd.lipschitzOnWith.continuousOn.continuousAt (ball_mem_nhds x hr)

theorem Local.continuousOn (hf : Local f s) : ContinuousOn f s :=
  fun _ hx => (hf.continuousAt hx).continuousWithinAt

/-- At each point, any chart preserving distances near the image gives
a Euclidean affine expression on a neighbourhood of the point. -/
theorem Local.affine_chart (hf : Local f s) (hx : x ∈ s)
    {φ : Y → X} {u : Set Y} (hφ : DistOn φ u) (hu : u ∈ 𝓝 (f x)) :
    ∃ A : X ≃ᵃⁱ[ℝ] X, (φ ∘ f) =ᶠ[𝓝 x] A := by
  obtain ⟨r, hr, _, hd⟩ := hf x hx
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds x hr) ((hf.continuousAt hx).preimage_mem_nhds hu))
  have he : DistOn (φ ∘ f) (ball x δ) :=
    hφ.comp (hd.mono (hsub.trans inter_subset_left)) (hsub.trans inter_subset_right)
  obtain ⟨A, hA⟩ := he.exists_affine hδ
  exact ⟨A, mem_of_superset (ball_mem_nhds x hδ) (fun _ hz => hA hz)⟩

/-- Local agreement at a single point propagates throughout the domain. -/
theorem Local.eqOn (hf : Local f s) (hg : Local g s) (hY : Charts Y)
    (hc : IsPreconnected s) (hx : x ∈ s) (he : f =ᶠ[𝓝 x] g) : EqOn f g s := by
  let D := {z | f =ᶠ[𝓝 z] g}
  have hopen : IsOpen D := isOpen_setOf_eventually_nhds
  suffices h : s ⊆ D from fun _ hz => EventuallyEq.eq_of_nhds (h hz)
  refine hc.subset_of_closure_inter_subset hopen ⟨x, hx, he⟩ ?_
  rintro z ⟨hz, hzs⟩
  have hfz := hf.continuousAt hzs
  have hgz := hg.continuousAt hzs
  have hez : f z = g z := by
    by_contra hne
    have hu := (hfz.dist hgz).eventually_ne (dist_ne_zero.mpr hne)
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff_nhds.mp hz _ hu
    exact ha (dist_eq_zero.mpr (EventuallyEq.eq_of_nhds ha'))
  obtain ⟨r, hr, φ, _, hi, _⟩ := hY (f z)
  have h₁ := ball_mem_nhds (f z) hr
  have h₂ : ball (f z) r ∈ 𝓝 (g z) := hez ▸ h₁
  obtain ⟨A, hA⟩ := hf.affine_chart hzs hi h₁
  obtain ⟨B, hB⟩ := hg.affine_chart hzs hi h₂
  have hAB : A = B := by
    obtain ⟨a, ⟨ha, hb⟩, ha'⟩ := mem_closure_iff_nhds.mp hz _
      (hA.eventuallyEq_nhds.and hB.eventuallyEq_nhds)
    have hag : f =ᶠ[𝓝 a] g := ha'
    exact affine_ext (ha.symm.trans ((hag.fun_comp φ).trans hb))
  subst B
  change f =ᶠ[𝓝 z] g
  filter_upwards [hfz.preimage_mem_nhds h₁, hgz.preimage_mem_nhds h₂, hA, hB]
    with y hy hy' ha hb using hi.injOn hy hy' (ha.trans hb.symm)

theorem Local.dist_le (hf : Local f s) (hc : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ dist x y := by
  let p : ℝ → X := AffineMap.lineMap x y
  have hpc : Continuous p := AffineMap.lineMap_continuous
  have hp : MapsTo p (Icc 0 1) s := fun _ ht => hc.lineMap_mem hx hy ht
  let D := {t : ℝ | dist (f x) (f (p t)) ≤ t * dist x y}
  have hd : IsClosed (D ∩ Icc 0 1) := by
    have hcont : ContinuousOn (fun t => dist (f x) (f (p t)) - t * dist x y) (Icc 0 1) :=
      fun t ht => ContinuousAt.continuousWithinAt ((continuousAt_const.dist ((hf.continuousAt (hp ht)).comp hpc.continuousAt)).sub
        (continuousAt_id.mul continuousAt_const))
    rw [inter_comm]
    simpa only [D, preimage_setOf_eq, Iic, sub_nonpos] using
      hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 0))
  have h₀ : (0:ℝ) ∈ D := by simp [D, p]
  have hfull : Icc (0:ℝ) 1 ⊆ D := by
    apply hd.Icc_subset_of_forall_mem_nhdsWithin h₀
    rintro t ⟨ht, ht'⟩
    obtain ⟨r, hr, _, hfr⟩ := hf _ (hp ⟨ht'.1, ht'.2.le⟩)
    have hnear := hpc.continuousAt.preimage_mem_nhds (ball_mem_nhds (p t) hr)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin] with u hu htu
    change dist (f x) (f (p u)) ≤ u * dist x y
    refine (dist_triangle _ (f (p t)) _).trans ?_
    rw [hfr _ (mem_ball_self hr) _ hu, dist_lineMap_lineMap, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (le_of_lt htu))]
    change dist (f x) (f (p t)) ≤ t * dist x y at ht
    linarith
  simpa [D, p] using hfull (right_mem_Icc.mpr zero_le_one)

theorem Local.lipschitzOnWith (hf : Local f s) (hc : Convex ℝ s) :
    LipschitzOnWith 1 f s :=
  LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => by simpa using hf.dist_le hc hx hy

end Curvature.Harmonic.Flat
