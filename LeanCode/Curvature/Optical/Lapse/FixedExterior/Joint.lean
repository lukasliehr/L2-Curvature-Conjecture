import Curvature.Optical.Lapse.FixedExterior.Slices

/-!
# Joint smoothness on a closed slab and the sphere

Input for `st:lapse:fixed-exterior:bound`. For a set `K` with unique differentials, smoothness on
`K × 𝕊²` is the smoothness of the radial extension on `K × (ℝ³ ∖ {0})`. The derivatives within
`K` at a fixed angle are derivatives of the extension in the directions `(v,0)`, so the class is
closed under them. It is also closed under the algebraic operations and under affine insertions.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Angular (Space Sphere)
open Initial.Coercivity (radial radial_unit)

variable {V W E F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set V} {f g : V × Sphere → E}

/-- Smooth functions on the product of a set and the sphere. -/
def JointOn (K : Set V) (f : V × Sphere → E) : Prop :=
  ContMDiffOn (𝓘(ℝ,V).prod (𝓡 2)) 𝓘(ℝ,E) ∞ f (K ×ˢ univ)

/-- The radial extension in the angle. -/
def extend (f : V × Sphere → E) (z : V × Space) : E := f (z.1,radial z.2)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem extend_unit (f : V × Sphere → E) (v : V) (θ : Sphere) : extend f (v,θ.val) = f (v,θ) :=
  congrArg (fun ν => f (v,ν)) (radial_unit θ)

/-- A smooth function on `K × (ℝ³ ∖ {0})` restricts to a smooth function on `K × 𝕊²`. -/
theorem jointOn_restrict {H : V × Space → E} (hH : ContDiffOn ℝ ∞ H (K ×ˢ {0}ᶜ)) :
    JointOn K fun z => H (z.1,z.2.val) := by
  have h : ContMDiff (𝓘(ℝ,V).prod (𝓡 2)) 𝓘(ℝ,V × Space) ∞
      (fun z : V × Sphere => (z.1,z.2.val)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk (contMDiff_coe_sphere.comp contMDiff_snd)
  exact hH.contMDiffOn.comp h.contMDiffOn fun z hz => ⟨hz.1,ne_zero_of_mem_unit_sphere z.2⟩

theorem JointOn.congr (hf : JointOn K f) (h : ∀ v ∈ K, ∀ θ, g (v,θ) = f (v,θ)) : JointOn K g :=
  ContMDiffOn.congr hf fun z hz => h z.1 hz.1 z.2

theorem jointOn_iff : JointOn K f ↔ ContDiffOn ℝ ∞ (extend f) (K ×ˢ {0}ᶜ) := by
  constructor
  · intro hf q hq
    have h1 : ContMDiffAt 𝓘(ℝ,V × Space) (𝓡 2) ∞ (fun q : V × Space => radial q.2) q :=
      (PhaseSlab.radial_smooth_at hq.2).comp q contDiff_snd.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ,V × Space) (𝓘(ℝ,V).prod (𝓡 2)) ∞
        (fun q : V × Space => (q.1,radial q.2)) q :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk h1
    have h3 : ContMDiffWithinAt (𝓘(ℝ,V).prod (𝓡 2)) 𝓘(ℝ,E) ∞ f (K ×ˢ univ)
        (q.1,radial q.2) := hf _ ⟨hq.1,mem_univ _⟩
    have hm : MapsTo (fun q : V × Space => (q.1,radial q.2)) (K ×ˢ {0}ᶜ)
        (K ×ˢ (univ : Set Sphere)) := fun p hp => ⟨hp.1,mem_univ _⟩
    exact (ContMDiffWithinAt.comp q h3 h2.contMDiffWithinAt hm).contDiffWithinAt
  · exact fun h => (jointOn_restrict h).congr fun v _ θ => (extend_unit f v θ).symm

theorem unique_sector (hK : UniqueDiffOn ℝ K) : UniqueDiffOn ℝ (K ×ˢ ({0}ᶜ : Set Space)) :=
  hK.prod isOpen_compl_singleton.uniqueDiffOn

/-- The derivatives within `K` at a fixed angle are jointly smooth. -/
theorem JointOn.within (hf : JointOn K f) (hK : UniqueDiffOn ℝ K) :
    JointOn K fun z => fderivWithin ℝ (fun y => f (y,z.2)) K z.1 := by
  have hE := jointOn_iff.mp hf
  let A : (V × Space →L[ℝ] E) →L[ℝ] (V →L[ℝ] E) :=
    ContinuousLinearMap.precomp E (ContinuousLinearMap.inl ℝ V Space)
  have hA : ContDiff ℝ ∞ fun q : V × Space →L[ℝ] E => A q :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V × Space →L[ℝ] E) (F := V →L[ℝ] E) A
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ (extend f) (K ×ˢ {0}ᶜ)) (K ×ˢ {0}ᶜ) :=
    hE.fderivWithin (unique_sector hK) (by simp)
  refine (jointOn_restrict (hA.comp_contDiffOn hd)).congr fun v hv θ => ?_
  have hz : (v,θ.val) ∈ K ×ˢ ({0}ᶜ : Set Space) := ⟨hv,ne_zero_of_mem_unit_sphere θ⟩
  have h1 := HasFDerivWithinAt.comp (g := extend f) (f := fun y : V => (y,θ.val)) (s := K) v
    ((hE.differentiableOn (by simp) _ hz).hasFDerivWithinAt)
    (hasFDerivAt_prodMk_left v θ.val).hasFDerivWithinAt
    fun y hy => ⟨hy,ne_zero_of_mem_unit_sphere θ⟩
  have h2 : (extend f ∘ fun y : V => (y,θ.val)) = fun y => f (y,θ) :=
    funext fun y => extend_unit f y θ
  rw [h2] at h1
  exact h1.fderivWithin (hK v hv)

/-- The second derivatives within `K` at a fixed angle are jointly smooth. -/
theorem JointOn.within_twice (hf : JointOn K f) (hK : UniqueDiffOn ℝ K) :
    JointOn K fun z => fderivWithin ℝ (fderivWithin ℝ (fun y => f (y,z.2)) K) K z.1 :=
  (hf.within hK).within hK

theorem JointOn.mono {K' : Set V} (hf : JointOn K f) (h : K' ⊆ K) : JointOn K' f :=
  ContMDiffOn.mono hf (prod_mono h Subset.rfl)

/-- A smooth substitution in the base. -/
theorem JointOn.base (hf : JointOn K f) {φ : W → V} {K' : Set W} (hφ : ContDiffOn ℝ ∞ φ K')
    (h : MapsTo φ K' K) : JointOn K' fun z => f (φ z.1,z.2) := by
  refine jointOn_iff.mpr ((jointOn_iff.mp hf).comp (f := fun z : W × Space => (φ z.1,z.2)) ?_
    fun z hz => ⟨h hz.1,hz.2⟩)
  exact (hφ.comp contDiffOn_fst fun z hz => hz.1).prodMk contDiffOn_snd

theorem JointOn.at_angle (hf : JointOn K f) (θ : Sphere) : ContDiffOn ℝ ∞ (fun v => f (v,θ)) K :=
  contMDiffOn_iff_contDiffOn.mp
    (ContMDiffOn.comp hf (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      fun _ hy => ⟨hy,mem_univ θ⟩)

theorem JointOn.continuousOn (hf : JointOn K f) : ContinuousOn f (K ×ˢ univ) :=
  ContMDiffOn.continuousOn hf

theorem jointOn_base {g : V → E} (hg : ContDiffOn ℝ ∞ g K) : JointOn K fun z => g z.1 :=
  jointOn_iff.mpr (hg.comp contDiffOn_fst fun _ hz => hz.1)

theorem jointOn_angle : JointOn K fun z => (z.2.val : Space) :=
  jointOn_restrict (H := fun z => z.2) contDiffOn_snd

section Operations

theorem JointOn.comp_on {φ : E → F} {U : Set E} (hφ : ContDiffOn ℝ ∞ φ U) (hf : JointOn K f)
    (h : ∀ v ∈ K, ∀ θ, f (v,θ) ∈ U) : JointOn K fun z => φ (f z) :=
  jointOn_iff.mpr (hφ.comp (jointOn_iff.mp hf) fun z hz => h z.1 hz.1 _)

theorem JointOn.post {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (hf : JointOn K f) :
    JointOn K fun z => φ (f z) := hf.comp_on hφ.contDiffOn fun _ _ _ => mem_univ _

theorem JointOn.pair {g : V × Sphere → F} (hf : JointOn K f) (hg : JointOn K g) :
    JointOn K fun z => (f z,g z) :=
  jointOn_iff.mpr ((jointOn_iff.mp hf).prodMk (jointOn_iff.mp hg))

theorem JointOn.add (hf : JointOn K f) (hg : JointOn K g) : JointOn K fun z => f z + g z :=
  jointOn_iff.mpr ((jointOn_iff.mp hf).add (jointOn_iff.mp hg))

theorem JointOn.sub (hf : JointOn K f) (hg : JointOn K g) : JointOn K fun z => f z - g z :=
  jointOn_iff.mpr ((jointOn_iff.mp hf).sub (jointOn_iff.mp hg))

theorem JointOn.neg (hf : JointOn K f) : JointOn K fun z => -f z :=
  jointOn_iff.mpr (jointOn_iff.mp hf).neg

theorem JointOn.sum {ι : Type*} {s : Finset ι} {f : ι → V × Sphere → E}
    (hf : ∀ i ∈ s, JointOn K (f i)) : JointOn K fun z => ∑ i ∈ s, f i z :=
  jointOn_iff.mpr (ContDiffOn.sum fun i hi => jointOn_iff.mp (hf i hi))

theorem JointOn.prod {ι : Type*} {s : Finset ι} {f : ι → V × Sphere → ℝ}
    (hf : ∀ i ∈ s, JointOn K (f i)) : JointOn K fun z => ∏ i ∈ s, f i z :=
  jointOn_iff.mpr (contDiffOn_prod fun i hi => jointOn_iff.mp (hf i hi))

theorem JointOn.apply {L : V × Sphere → E →L[ℝ] F} {g : V × Sphere → E} (hL : JointOn K L)
    (hg : JointOn K g) : JointOn K fun z => L z (g z) :=
  jointOn_iff.mpr ((jointOn_iff.mp hL).clm_apply (jointOn_iff.mp hg))

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {a b : V × Sphere → 𝔸}

theorem JointOn.mul (ha : JointOn K a) (hb : JointOn K b) : JointOn K fun z => a z * b z :=
  jointOn_iff.mpr ((jointOn_iff.mp ha).mul (jointOn_iff.mp hb))

theorem JointOn.pow (ha : JointOn K a) (m : ℕ) : JointOn K fun z => a z ^ m :=
  jointOn_iff.mpr ((jointOn_iff.mp ha).pow m)

theorem JointOn.inv {a : V × Sphere → ℝ} (ha : JointOn K a) (h : ∀ v ∈ K, ∀ θ, a (v,θ) ≠ 0) :
    JointOn K fun z => (a z)⁻¹ :=
  jointOn_iff.mpr ((jointOn_iff.mp ha).inv fun z hz => h z.1 hz.1 _)

end Operations
end Curvature.Optical.Lapse.FixedExterior
