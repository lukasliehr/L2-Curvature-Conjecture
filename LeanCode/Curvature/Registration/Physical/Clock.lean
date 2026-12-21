import Curvature.Registration.Physical.Change

/-!
# Ambient clock and velocity under a change of time

The affine sign is applied to the full differential on tangent spaces
even at a cap. Past curves use the reversed parameter interval, which
interchanges the endpoint tests in the definition of inextendibility.

See `st:registration:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)

namespace Change

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J K : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    (c : Change J K)


local notation "R" => 𝓘(ℝ,ℝ)

theorem smooth_clock (ht : SmoothScalar I t) : SmoothScalar I (c.clock t) := by
  intro p a hp
  obtain ⟨τ,D,hτ⟩ := ht p a hp
  exact ⟨c.e ∘ τ,D,hτ.isOpen,hτ.mem,c.smooth.comp_contDiffOn hτ.smooth,
    fun z hz hu => congrArg c.e (hτ.agrees z hz hu)⟩

theorem clock_regular (ht : ContMDiff I R 1 t) : ContMDiff I R 1 (c.clock t) :=
  (c.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contMDiff.comp ht

theorem d_clock (ht : ContMDiff I R 1 t) (p : M) :
    mvfderiv I (c.clock t) p = c.slope • mvfderiv I t p := by
  have hd := c.derivative (t p)
  have he := mfderiv_comp p hd.differentiableAt.mdifferentiableAt
    (ht.mdifferentiable one_ne_zero p)
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at he
  ext v
  refine (DFunLike.congr_fun he v).trans ?_
  change mvfderiv I t p v • c.slope = c.slope • mvfderiv I t p v
  exact mul_comm _ _

theorem gradient_eq (ht : ContMDiff I R 1 t) (p : M) :
    gradient I g (c.clock t) p = c.slope • gradient I g t p := by
  rw [gradient,gradient,c.d_clock ht,map_smul]

theorem square_eq (ht : ContMDiff I R 1 t) (p : M) :
    clockSquare I g (c.clock t) p = clockSquare I g t p := by
  unfold clockSquare
  rw [c.gradient_eq ht]
  rcases c.sign with he|he <;> simp [he]

theorem lapse_eq (ht : ContMDiff I R 1 t) (p : M) :
    lapse I g (c.clock t) p = lapse I g t p := by rw [lapse,lapse,c.square_eq ht]

theorem normal_eq (ht : ContMDiff I R 1 t) (p : M) :
    normal I g (c.clock t) p = c.slope • normal I g t p := by
  rw [normal,normal,c.lapse_eq ht,c.gradient_eq ht,smul_comm]

theorem velocity_eq (ht : ContMDiff I R 1 t) (p : M) :
    normalVelocity I g (c.clock t) p = c.slope • normalVelocity I g t p := by
  rw [normalVelocity,normalVelocity,c.lapse_eq ht,c.normal_eq ht,smul_comm]

theorem cauchy (ht : ContMDiff I R 1 t)
    (h : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s) :
    ∀ s ∈ K.carrier, Causal.Cauchy I g (normal I g (c.clock t)) (I.boundary M) (c.clock t) s := by
  intro s hs
  apply Causal.Cauchy.of_future
  intro D f hf hi
  have hn : normal I g (c.clock t) = c.slope • normal I g t := funext (c.normal_eq ht)
  rw [hn] at hf
  have H := h _ ((c.mem_symm s).mpr hs)
  have he : ∃! u : D, t (f u.val) = c.e.symm s := by
    rcases c.sign with he|he
    · rw [he,one_smul] at hf
      exact H D f (.inl ⟨hf,hi⟩)
    · rw [he,neg_one_smul] at hf
      exact H D f (.inr ⟨hf,Causal.inextendible_reverse.mpr hi⟩)
  obtain ⟨u,hu,hu'⟩ := he
  exact ⟨u,c.e.apply_eq_iff_eq_symm_apply.mpr hu,
    fun v hv => hu' v (c.e.apply_eq_iff_eq_symm_apply.mp hv)⟩

theorem param (ht : ContMDiff I R 1 t) (P : Temporal.Parametrization I g J t F) :
    Temporal.Parametrization I g K (c.clock t) (c.labels F) := by
  let e := c.index.symm.prodCongr (Homeomorph.refl N)
  refine ⟨P.embedding.comp e.isEmbedding,P.onto.comp e.surjective,?_,?_,?_,?_,?_⟩
  · intro s hs x
    rw [clock,labels,P.level _ ((c.mem_symm s).mpr hs),c.e.apply_symm_apply]
  · exact fun s hs => P.smooth _ ((c.mem_symm s).mpr hs)
  · exact fun s hs => P.immersion _ ((c.mem_symm s).mpr hs)
  · intro χ hχ a
    refine c.boxes (P.regular χ hχ a) ?_
    exact fun z hz => ⟨⟨(c.mem_symm z.1).mpr hz.1.1,hz.1.2⟩,hz.2⟩
  · intro s hs x a ha
    have H := P.velocity _ ((c.mem_symm s).mpr hs) x a ha
    rw [c.velocity_eq ht,map_smul]
    exact H.scomp s (c.inverse s).hasDerivWithinAt (fun r hr => (c.mem_symm r).mpr hr)

end Change
end Curvature.Registration
