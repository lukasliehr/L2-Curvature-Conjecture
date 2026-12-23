import Curvature.Aggregation.SignedPrefix.Charts

/-!
# Transported charts in smooth angular frames

Definition `st:zp-s136:signed-prefix`, the smoothness of the section charts. The charts of an
increasing phase and their inverses are smooth in time, space and angle in one description if and
only if their coordinates in every smooth orthonormal frame of the planes `ω^⊥` are. Near every
angle there is such a frame, so it is enough to test one frame near every angle.
-/

open Filter Set Module Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff InnerProductSpace Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere ChartPlane planeAt)
open Optical Optical.AngularGeometry
open Optical.NormalizedPhase (AngularBasis SmoothAngles SmoothFrame exists_smoothFrame)
open Strategy.Provisional (planeCoordinates)
open TransportCap (Plane RayChart)

section Angles

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {I : Set ℝ} {O O' : Set Sphere}

theorem smoothAngles_mono {f : ℝ × X × Sphere → Y} (hf : SmoothAngles I O f) (hO : O' ⊆ O) :
    SmoothAngles I O' f :=
  fun ξ hξ t ht x θ hs hθ => hf ξ hξ t ht x θ hs (hO hθ)

/-- Smoothness near every angle is smoothness. -/
theorem smoothAngles_local {f : ℝ × X × Sphere → Y}
    (h : ∀ θ, ∃ O : Set Sphere, θ ∈ O ∧ SmoothAngles I O f) : SmoothAngles I univ f :=
  fun ξ hξ t ht x θ hs _ => by
    obtain ⟨O,hO,hf⟩ := h θ
    exact hf ξ hξ t ht x θ hs hO

/-- A smooth function of the angle. -/
theorem smoothAngles_angle {g : Sphere → Y} (hO : IsOpen O)
    (hg : ContMDiffOn (𝓡 2) 𝓘(ℝ,Y) ∞ g O) :
    SmoothAngles I O fun z : ℝ × X × Sphere => g z.2.2 := by
  intro ξ hξ t ht x θ hs hθ
  let W : Set ChartPlane := ξ.target ∩ ξ.symm ⁻¹' O
  have hW : IsOpen W := ξ.isOpen_inter_preimage_symm hO
  have h1 : ContDiffOn ℝ ∞ (fun y => g (ξ.symm y)) W := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hg.comp ((contMDiffOn_symm_of_mem_maximalAtlas hξ).mono inter_subset_left)
      inter_subset_right
  have hw : ξ θ ∈ W := ⟨ξ.map_source hs,by change ξ.symm (ξ θ) ∈ O; rwa [ξ.left_inv hs]⟩
  exact ⟨{z | z.2.2 ∈ W},fun z => g (ξ.symm z.2.2),
    hW.preimage (continuous_snd.comp continuous_snd),hw,
    h1.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun z hz => hz,.rfl⟩

/-- A smooth function of the space variable. -/
theorem smoothAngles_space {g : X → Y} (hg : ContDiff ℝ ∞ g) :
    SmoothAngles I O fun z : ℝ × X × Sphere => g z.2.1 := fun _ _ _ _ _ _ _ _ =>
  ⟨univ,fun z => g z.2.1,isOpen_univ,mem_univ _,
    (hg.comp (contDiff_fst.comp contDiff_snd)).contDiffOn,.rfl⟩

variable {e : ∀ θ : Sphere, AngularBasis θ}

/-- The coordinates of a smooth vector field in a smooth frame. -/
theorem smoothAngles_coordinates (he : SmoothFrame O e) {f : ℝ × X × Sphere → Space}
    (hf : SmoothAngles I O f) :
    SmoothAngles I O fun z => planeCoordinates (e z.2.2) (f z) := by
  have h1 (i : Fin 2) : SmoothAngles I O fun z : ℝ × X × Sphere =>
      ⟪(e z.2.2 i : Space),f z⟫_ℝ :=
    ((smoothAngles_angle he.isOpen (he.smooth i)).pair hf).map
      (a := fun w : Space × Space => ⟪w.1,w.2⟫_ℝ) (contDiff_fst.inner ℝ contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun w : ℝ × ℝ => (WithLp.toLp 2 ![w.1,w.2] : Plane) := by
    refine contDiff_euclidean.mpr fun i => ?_
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
  refine (((h1 0).pair (h1 1)).map h2).congr he.isOpen fun t _ x θ _ => ?_
  ext i
  fin_cases i <;> rfl

/-- The vector with smooth coordinates in a smooth frame. -/
theorem smoothAngles_vector (he : SmoothFrame O e) {f : ℝ × X × Sphere → Plane}
    (hf : SmoothAngles I O f) : SmoothAngles I O fun z => planeVector (e z.2.2) (f z) := by
  have h1 (i : Fin 2) : SmoothAngles I O fun z : ℝ × X × Sphere =>
      f z i • (e z.2.2 i : Space) :=
    (hf.pair (smoothAngles_angle he.isOpen (he.smooth i))).map
      (a := fun w : Plane × Space => w.1 i • w.2)
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst).smul contDiff_snd)
  refine (((h1 0).pair (h1 1)).map (a := fun w : Space × Space => w.1 + w.2)
    (contDiff_fst.add contDiff_snd)).congr he.isOpen fun t _ x θ _ => ?_
  exact Fin.sum_univ_two _

end Angles

section Frames

variable {J : Time.Domain} {D : NormalSlab J Space Space} {P : SpherePhase D} {K : ℝ}
    (chart : ∀ θ, RayChart D (P.phase θ) K) (basis : ∀ θ, AngularBasis θ)

/-- The transported chart in the coordinates of a frame. -/
def frameLabels (e : ∀ θ : Sphere, AngularBasis θ) (z : ℝ × Space × Sphere) : Plane :=
  planeCoordinates (e z.2.2) (planeVector (basis z.2.2) ((chart z.2.2).y z.1 z.2.1))

/-- The inverse chart in the coordinates of a frame. -/
def frameInverse (e : ∀ θ : Sphere, AngularBasis θ) (z : ℝ × (ℝ × Plane) × Sphere) : Space :=
  (chart z.2.2).x z.1 (z.2.1.1,planeCoordinates (basis z.2.2) (planeVector (e z.2.2) z.2.1.2))

/-- In every frame the two maps are inverse to each other, and the first coordinate is `u_ω`. -/
theorem frame_inverse (e : ∀ θ : Sphere, AngularBasis θ) {t : ℝ} (ht : t ∈ J.carrier)
    (θ : Sphere) :
    (∀ x, frameInverse chart basis e
      (t,(P.u (t,x,θ),frameLabels chart basis e (t,x,θ)),θ) = x) ∧
    ∀ s y, P.u (t,frameInverse chart basis e (t,(s,y),θ),θ) = s ∧
      frameLabels chart basis e (t,frameInverse chart basis e (t,(s,y),θ),θ) = y := by
  refine ⟨fun x => ?_,fun s y => ⟨(chart θ).level t ht _,?_⟩⟩
  · change (chart θ).x t (P.u (t,x,θ),planeCoordinates (basis θ) (planeVector (e θ)
      (planeCoordinates (e θ) (planeVector (basis θ) ((chart θ).y t x))))) = x
    rw [planeCoordinates_change,planeCoordinates_vector]
    exact (chart θ).left t ht x
  · change planeCoordinates (e θ) (planeVector (basis θ) ((chart θ).y t ((chart θ).x t
      (s,planeCoordinates (basis θ) (planeVector (e θ) y))))) = y
    rw [(chart θ).right t ht,planeCoordinates_change,planeCoordinates_vector]

/-- Projecting twice changes nothing. -/
theorem planeCoordinates_project {θ : Sphere} (a b : AngularBasis θ) (w : Space) :
    planeCoordinates a (planeVector b (planeCoordinates b w)) = planeCoordinates a w := by
  rw [Strategy.Provisional.planeCoordinates_eq,planeVector_eq,
    Strategy.Provisional.planeCoordinates_eq,LinearIsometryEquiv.symm_apply_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    ← Strategy.Provisional.planeCoordinates_eq]

/-- The charts and their inverses are smooth in the description by vectors of `ω^⊥` if and only if
they are smooth in every smooth local frame. It is enough to have one such frame near every
angle. -/
theorem smooth_iff_frames :
    ((SmoothAngles J.carrier univ fun z : ℝ × Space × Sphere =>
        planeVector (basis z.2.2) ((chart z.2.2).y z.1 z.2.1)) ∧
      SmoothAngles J.carrier univ fun z : ℝ × (ℝ × Space) × Sphere =>
        (chart z.2.2).x z.1 (z.2.1.1,planeCoordinates (basis z.2.2) z.2.1.2)) ↔
    ∀ θ₀, ∃ (O : Set Sphere) (e : ∀ θ : Sphere, AngularBasis θ), θ₀ ∈ O ∧ SmoothFrame O e ∧
      SmoothAngles J.carrier O (frameLabels chart basis e) ∧
      SmoothAngles J.carrier O (frameInverse chart basis e) := by
  constructor
  · rintro ⟨h1,h2⟩ θ₀
    obtain ⟨O,e,hO,he⟩ := exists_smoothFrame θ₀
    refine ⟨O,e,hO,he,smoothAngles_coordinates he (smoothAngles_mono h1 (subset_univ O)),?_⟩
    have h3 : SmoothAngles J.carrier O fun z : ℝ × (ℝ × Plane) × Sphere =>
        (z.2.1.1,planeVector (e z.2.2) z.2.1.2) :=
      (smoothAngles_space contDiff_fst).pair
        (smoothAngles_vector he (smoothAngles_space contDiff_snd))
    exact (smoothAngles_mono h2 (subset_univ O)).substitute h3
  · intro h
    refine ⟨smoothAngles_local fun θ₀ => ?_,smoothAngles_local fun θ₀ => ?_⟩
    · obtain ⟨O,e,hO,he,h1,-⟩ := h θ₀
      exact ⟨O,hO,(smoothAngles_vector he h1).congr he.isOpen fun t _ x θ _ =>
        (planeCoordinates_change (e θ) (basis θ) _).symm⟩
    · obtain ⟨O,e,hO,he,-,h2⟩ := h θ₀
      have h3 : SmoothAngles J.carrier O fun z : ℝ × (ℝ × Space) × Sphere =>
          (z.2.1.1,planeCoordinates (e z.2.2) z.2.1.2) :=
        (smoothAngles_space contDiff_fst).pair
          (smoothAngles_coordinates he (smoothAngles_space contDiff_snd))
      refine ⟨O,hO,(h2.substitute h3).congr he.isOpen fun t _ x θ _ => ?_⟩
      exact congrArg (fun y => (chart θ).x t (x.1,y))
        (planeCoordinates_project (basis θ) (e θ) x.2).symm

end Frames

namespace TransportedCharts

variable {J : Time.Domain} {D : NormalSlab J Space Space} {P : SpherePhase D} {K : ℝ}

/-- The chart and the inverse are smooth in every smooth local angular frame. -/
theorem frames (c : TransportedCharts P K) {O : Set Sphere} {e : ∀ θ : Sphere, AngularBasis θ}
    (he : SmoothFrame O e) : SmoothAngles J.carrier O (frameLabels c.chart c.basis e) ∧
      SmoothAngles J.carrier O (frameInverse c.chart c.basis e) := by
  refine ⟨smoothAngles_coordinates he (smoothAngles_mono c.smooth (subset_univ O)),?_⟩
  have h3 : SmoothAngles J.carrier O fun z : ℝ × (ℝ × Plane) × Sphere =>
      (z.2.1.1,planeVector (e z.2.2) z.2.1.2) :=
    (smoothAngles_space contDiff_fst).pair
      (smoothAngles_vector he (smoothAngles_space contDiff_snd))
  exact (smoothAngles_mono c.smooth_inverse (subset_univ O)).substitute h3

/-- Transported charts from one smooth frame near every angle. -/
def ofFrames (chart : ∀ θ, RayChart D (P.phase θ) K) (basis : ∀ θ, AngularBasis θ)
    (h : ∀ θ₀, ∃ (O : Set Sphere) (e : ∀ θ : Sphere, AngularBasis θ), θ₀ ∈ O ∧ SmoothFrame O e ∧
      SmoothAngles J.carrier O (frameLabels chart basis e) ∧
      SmoothAngles J.carrier O (frameInverse chart basis e)) : TransportedCharts P K :=
  ⟨chart,basis,((smooth_iff_frames chart basis).mpr h).1,
    ((smooth_iff_frames chart basis).mpr h).2⟩

end TransportedCharts

end Curvature.Aggregation
