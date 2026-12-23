import Curvature.Optical.Lapse.FixedExterior.Words
import Curvature.Optical.PhaseSlab.AngularCommute
import Curvature.AngularCutoff.Arcs

/-!
# Spatial words at a fixed angle

Inputs for `st:x3-133:spatial-exterior` and `st:lapse:fixed-exterior:bound`. A smooth function
on `O × 𝕊²` has a radial extension on `O × (ℝ³ ∖ {0})`. The spatial derivatives at a fixed
angle are derivatives of the extension in the directions `(v,0)`. Hence they are jointly smooth
and commute with the round differential.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Sobolev
open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Initial.Cap.Outer (lift)
open Initial.Coercivity (radial radial_unit)

section Product
variable {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (V × W)} {F : V × W → E}
    {k : ℕ}

/-- The inclusion of the first directions. -/
def first (l : List V) : List (V × W) := l.map fun v => (v,0)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℝ W] in
theorem first_length (l : List V) : (first (W := W) l).length = l.length := List.length_map _

/-- A word in the first directions acts on the slice. -/
theorem slice_word (hU : IsOpen U) (hF : ContDiffOn ℝ k F U) {l : List V} (hl : l.length ≤ k)
    {z : V × W} (hz : z ∈ U) :
    directional (first l) F z = directional l (fun y => F (y,z.2)) z.1 := by
  induction l generalizing z with
  | nil => rfl
  | cons v l ih =>
    have hl' : l.length + 1 ≤ k := hl
    have hd : DifferentiableAt ℝ (directional (first (W := W) l) F) (z.1,z.2) :=
      ((directional_contDiffOn (k := 1) hU hF (by rw [first_length]; omega)).contDiffAt
        (hU.mem_nhds hz)).differentiableAt (by simp)
    have h := HasFDerivAt.comp (g := directional (first (W := W) l) F)
      (f := fun y : V => (y,z.2)) z.1 hd.hasFDerivAt (hasFDerivAt_prodMk_left z.1 z.2)
    have he : (directional (first (W := W) l) F ∘ fun y : V => (y,z.2)) =ᶠ[𝓝 z.1]
        directional l fun y => F (y,z.2) := by
      filter_upwards [(Continuous.prodMk_left z.2).continuousAt.preimage_mem_nhds
        (hU.mem_nhds hz)] with y hy
      exact ih (Nat.le_of_succ_le hl) hy
    change fderiv ℝ (directional (first (W := W) l) F) z (v,0) =
      fderiv ℝ (directional l fun y => F (y,z.2)) z.1 v
    rw [← he.fderiv_eq (𝕜 := ℝ), h.fderiv]
    rfl

end Product

section Sphere
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set Space}
    {f : Space × Sphere → E} {n : ℕ∞ω} {x : Space}

/-- The domain of the radial extension. -/
def sector (O : Set Space) : Set (Space × Space) := O ×ˢ {0}ᶜ

theorem sector_open (hO : IsOpen O) : IsOpen (sector O) := hO.prod isOpen_compl_singleton

theorem sector_point (hx : x ∈ O) (θ : Sphere) : (x,θ.val) ∈ sector O :=
  ⟨hx,ne_zero_of_mem_unit_sphere θ⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem lift_point (f : Space × Sphere → E) (x : Space) (θ : Sphere) :
    lift f (x,θ.val) = f (x,θ) := congrArg (fun ν => f (x,ν)) (radial_unit θ)

theorem lift_smoothOn (hn : n ≤ ∞)
    (hf : ContMDiffOn (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) n f (O ×ˢ univ)) :
    ContDiffOn ℝ n (lift f) (sector O) := by
  intro q hq
  have h1 : ContMDiffAt 𝓘(ℝ,Space × Space) (𝓡 2) n (fun q : Space × Space => radial q.2) q :=
    ((PhaseSlab.radial_smooth_at hq.2).of_le hn).comp q contDiff_snd.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ,Space × Space) (𝓘(ℝ,Space).prod (𝓡 2)) n
      (fun q : Space × Space => (q.1,radial q.2)) q :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk h1
  have h3 : ContMDiffWithinAt (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) n f (O ×ˢ univ)
      (q.1,radial q.2) := hf _ ⟨hq.1,mem_univ _⟩
  have hm : MapsTo (fun q : Space × Space => (q.1,radial q.2)) (sector O)
      (O ×ˢ (univ : Set Sphere)) := fun p hp => ⟨hp.1,mem_univ _⟩
  exact (ContMDiffWithinAt.comp q h3 h2.contMDiffWithinAt hm).contDiffWithinAt

/-- A function smooth on the sector is smooth on the product with the sphere. -/
theorem sector_smooth {F : Space × Space → E} (hF : ContDiffOn ℝ n F (sector O)) (hn : n ≤ ∞) :
    ContMDiffOn (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) n
      (fun z : Space × Sphere => F (z.1,z.2.val)) (O ×ˢ univ) := by
  have h : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,Space × Space) n
      (fun z : Space × Sphere => (z.1,z.2.val)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((contMDiff_coe_sphere.of_le (le_top.trans' hn)).comp
      contMDiff_snd)
  exact hF.contMDiffOn.comp h.contMDiffOn fun z hz => sector_point hz.1 z.2

variable (hO : IsOpen O) (hf : ContMDiffOn (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) ∞ f (O ×ˢ univ))
include hO hf

theorem word_lift (l : List Space) (hx : x ∈ O) (θ : Sphere) :
    directional l (fun y => f (y,θ)) x = directional (first l) (lift f) (x,θ.val) := by
  have h := slice_word (k := l.length) (sector_open hO)
    ((lift_smoothOn le_rfl hf).of_le (by exact_mod_cast le_top)) le_rfl (sector_point hx θ)
  rw [h]
  simp only [lift_point]

theorem lift_word_smooth (l : List (Space × Space)) :
    ContDiffOn ℝ ∞ (directional l (lift f)) (sector O) := by
  refine contDiffOn_infty.mpr fun m => ?_
  exact directional_contDiffOn (j := m + l.length) (sector_open hO)
    ((lift_smoothOn le_rfl hf).of_le (by exact_mod_cast le_top)) le_rfl

/-- The spatial derivatives at a fixed angle are jointly smooth. -/
theorem word_joint (l : List Space) : ContMDiffOn (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) ∞
    (fun z : Space × Sphere => directional l (fun y => f (y,z.2)) z.1) (O ×ˢ univ) :=
  (sector_smooth (lift_word_smooth hO hf (first l)) le_rfl).congr
    fun z hz => word_lift hO hf l hz.1 z.2

theorem word_angle (l : List Space) (hx : x ∈ O) :
    ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ fun θ => directional l (fun y => f (y,θ)) x := by
  refine contMDiffOn_univ.mp ?_
  exact (word_joint hO hf l).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    fun θ _ => ⟨hx,mem_univ θ⟩

omit hO in
theorem slice_smooth (θ : Sphere) : ContDiffOn ℝ ∞ (fun y => f (y,θ)) O :=
  contMDiffOn_iff_contDiffOn.mp
    (hf.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun _ hy => ⟨hy,mem_univ θ⟩)

/-- The round differential of a spatial derivative through the radial extension. -/
theorem angularD_word (l : List Space) (hx : x ∈ O) (θ : Sphere) (e : planeAt θ) :
    angularD (fun ν => directional l (fun y => f (y,ν)) x) θ e =
      fderiv ℝ (directional (first l) (lift f)) (x,θ.val) (0,e.val) := by
  have hd : DifferentiableAt ℝ (directional (first l) (lift f)) (x,θ.val) :=
    ((lift_word_smooth hO hf (first l)).contDiffAt
      ((sector_open hO).mem_nhds (sector_point hx θ))).differentiableAt (by simp)
  have h := HasFDerivAt.comp (g := directional (first l) (lift f)) (f := fun z : Space => (x,z))
    θ.val hd.hasFDerivAt (hasFDerivAt_prodMk_right x θ.val)
  rw [AngularCutoff.Arcs.angularD_ambient h.differentiableAt
    (.of_forall fun ν => (word_lift hO hf l hx ν).symm) e, h.fderiv]
  rfl

/-- Spatial derivatives commute with the round differential. The tangent plane of the sphere
does not depend on the base point. -/
theorem angularD_commute (l : List Space) (hx : x ∈ O) (θ : Sphere) :
    angularD (fun ν => directional l (fun y => f (y,ν)) x) θ =
      directional l (fun y => angularD (fun ν => f (y,ν)) θ) x := by
  have hs (y : Space) (hy : y ∈ O) (e : planeAt θ) : angularD (fun ν => f (y,ν)) θ e =
      fderiv ℝ (lift f) (y,θ.val) (0,e.val) := angularD_word hO hf [] hy θ e
  let A : (Space × Space →L[ℝ] E) →L[ℝ] (planeAt θ →L[ℝ] E) :=
    ContinuousLinearMap.precomp E
      ((ContinuousLinearMap.inr ℝ Space Space).comp (planeAt θ).subtypeL)
  have hq : EqOn (fun y => angularD (fun ν => f (y,ν)) θ)
      (fun y => A (fderiv ℝ (lift f) (y,θ.val))) O :=
    fun y hy => ContinuousLinearMap.ext fun e => hs y hy e
  have hF : ContDiffOn ℝ ∞ (fderiv ℝ (lift f)) (sector O) :=
    (lift_smoothOn le_rfl hf).fderiv_of_isOpen (sector_open hO) (by simp)
  have hc : ContDiffOn ℝ ∞ (fun y => angularD (fun ν => f (y,ν)) θ) O := by
    refine ContDiffOn.congr ?_ hq
    have hA : ContDiff ℝ ∞ fun q : Space × Space →L[ℝ] E => A q :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Space × Space →L[ℝ] E)
        (F := planeAt θ →L[ℝ] E) A
    exact hA.comp_contDiffOn (hF.comp (contDiff_prodMk_left θ.val).contDiffOn
      fun y hy => sector_point hy θ)
  refine ContinuousLinearMap.ext fun e => ?_
  have h1 := words_map (k := l.length) hO (hc.of_le (by exact_mod_cast le_top))
    (ContinuousLinearMap.apply ℝ E e) le_rfl hx
  change directional l (fun y => angularD (fun ν => f (y,ν)) θ e) x =
    directional l (fun y => angularD (fun ν => f (y,ν)) θ) x e at h1
  rw [← h1, angularD_word hO hf l hx θ e]
  have h2 := words_congr hO (fun y hy => hs y hy e) l hx
  rw [h2]
  have hk : ContDiffOn ℝ (l.length+1:ℕ) (lift f) (sector O) :=
    (lift_smoothOn le_rfl hf).of_le (by exact_mod_cast le_top)
  have h3 := slice_word (k := l.length) (l := l) (sector_open hO)
    (directional_contDiffOn (vs := [((0:Space),e.val)]) (sector_open hO) hk le_rfl) le_rfl
    (sector_point hx θ)
  change _ = directional l (fun y => directional [((0:Space),e.val)] (lift f) (y,θ.val)) x
  rw [← h3, ← words_append]
  change directional (((0:Space),e.val) :: first l) (lift f) (x,θ.val) = _
  refine directional_perm (sector_open hO) hk ?_ ?_ (sector_point hx θ)
  · rw [List.length_cons, first_length]
  · exact (List.perm_append_singleton _ _).symm

end Sphere
end Curvature.Optical.Lapse.FixedExterior
