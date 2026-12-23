import Curvature.Optical.FixedFace.Traces.Closed
import Curvature.Optical.PlaneEnergy.Face
import Curvature.Optical.Transported

/-!
# Normalized incoming faces

Definition `st:fd109-3:face`. The normal product and the optical data live on the open slab. At the
cap points of the relatively open phase domain they have smooth local extensions. The chart of the
level is smooth on the closed cylinder and has velocity `nL`. Every field on the face is read on
the open cylinder and extended to the caps by its limits. No positivity is assumed at the caps. The
Gram matrix of `(Y,Z₁,Z₂)` gives it on the face.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Traces

open Sharp (X)
open RaySup (strip)
open Coarea (ExtendsAt)
open ClosedData (times includeInterior cylinder coords scalar)
open NormalFoliation (Data)
open Transported (OpenFace)
open Atlas (coefficients differential coefficients_apply)
open Chart (Form)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {K S : ℝ}

local notation "𝓢" => 𝓘(ℝ,E)

/-- The time as a point of the open interval, equal to the midpoint for the other times. -/
def inside (hS : 0 < S) (t : ℝ) : times 0 S :=
  if h : t ∈ Ioo 0 S then ⟨t,h⟩ else ⟨S/2,⟨by linarith,by linarith⟩⟩

theorem inside_val (hS : 0 < S) {t : ℝ} (ht : t ∈ Ioo 0 S) : (inside hS t).val = t := by
  rw [inside,dif_pos ht]

/-- The coordinate vectors `Z_v = ∂_vΦ` of a section, as vectors of the slice. -/
def spaceZ (x : ℝ × X → M) (z : ℝ × X) : X →L[ℝ] TangentSpace 𝓢 (x z) :=
  mfderiv 𝓘(ℝ,X) 𝓢 (fun y => x (z.1,y)) z.2

/-- The induced metric `γ_t` of the sections, pulled back to the plane. -/
def sectionMetric (a : Data (E := E) (times 0 S) M) (x : ℝ × X → M) (z : ℝ × X) : Form X :=
  pullForm (spaceZ x z) (a.h z.1 (x z))

/-- Definition `st:fd109-3:face`. The set Ω represents the relatively open phase domain
`𝒪 = Ω ∩ ([0,S] × Σ)`. The optical data are given on its interior part. At its cap points the
lapse, the slice metric and the phase have smooth local extensions. The chart `Φ(t,y) = (t,x(t,y))`
is a smooth bijection onto `H = {U = v₀}`, an immersion with velocity `nL` in the interior. -/
structure Face (K S : ℝ) (a : Data (E := E) (times 0 S) M) where
  bound : 1 ≤ K
  time : S ∈ Ioc (0:ℝ) 1
  Ω : Set (ℝ × M)
  isOpen : IsOpen Ω
  U : ℝ × M → ℝ
  optical : Negative a (includeInterior ⁻¹' Ω)
  agrees : ∀ p ∈ includeInterior ⁻¹' Ω, optical.U p = U (includeInterior p)
  lapse_ext : ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ p ∈ Ω, p.1 = 0 ∨ p.1 = S → p.2 ∈ χ.source →
    ExtendsAt ∞ (cylinder 0 S E) (coords χ p) (a.lapseIn χ)
  spatial_ext : ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ p ∈ Ω, p.1 = 0 ∨ p.1 = S → p.2 ∈ χ.source →
    ExtendsAt ∞ (cylinder 0 S E) (coords χ p) (a.spatialIn χ)
  phase_ext : ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ p ∈ Ω, p.1 = 0 ∨ p.1 = S → p.2 ∈ χ.source →
    ExtendsAt ∞ (cylinder 0 S E) (coords χ p) (scalar χ U)
  v₀ : ℝ
  x : ℝ × X → M
  continuous : ContinuousOn x (strip S)
  chart : ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ z ∈ strip S, x z ∈ χ.source →
    ExtendsAt ∞ (strip S) z (χ ∘ x)
  bijective : BijOn (fun z => (z.1,x z)) (strip S) {p | p ∈ cylinder 0 S M ∩ Ω ∧ U p = v₀}
  interior : OpenFace optical (openStrip S) (fun z => (inside time.1 z.1,x z)) v₀
  metric : ∀ z ∈ strip S, ∀ w : X, K⁻¹ * ‖w‖ ^ 2 ≤ sectionMetric a x z w w ∧
    sectionMetric a x z w w ≤ K * ‖w‖ ^ 2
  lapse : ∀ z ∈ strip S, a.n (z.1,x z) ∈ Icc (1/2:ℝ) 1
  nullLapse : ∀ z ∈ openStrip S, optical.b (inside time.1 z.1,x z) ≤ K

namespace Face

variable {a : Data (E := E) (times 0 S) M} (H : Face K S a) {z : ℝ × X}
    {χ : OpenPartialHomeomorph M E}

/-- The point `Φ(z)` of the open slab. -/
def pt (z : ℝ × X) : times 0 S × M := (inside H.time.1 z.1,H.x z)

theorem pt_time (hz : z ∈ openStrip S) : (H.pt z).1.val = z.1 := inside_val H.time.1 hz.1

theorem pt_include (hz : z ∈ openStrip S) : includeInterior (H.pt z) = (z.1,H.x z) :=
  Prod.ext (H.pt_time hz) rfl

theorem maps (hz : z ∈ strip S) : (z.1,H.x z) ∈ H.Ω := (H.bijective.mapsTo hz).1.2

theorem pt_mem (hz : z ∈ openStrip S) : H.pt z ∈ includeInterior ⁻¹' H.Ω :=
  H.interior.maps hz

/-! ### Coordinates near a point of the face -/

theorem interior_box (hz : z ∈ strip S) (h : ¬(z.1 = 0 ∨ z.1 = S)) : z ∈ openStrip S := by
  push Not at h
  exact ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm h.1),lt_of_le_of_ne hz.1.2 h.2⟩,mem_univ _⟩

/-- `Φ` in a product chart. -/
def c (χ : OpenPartialHomeomorph M E) (z : ℝ × X) : ℝ × E := (z.1,χ (H.x z))

theorem c_maps (χ : OpenPartialHomeomorph M E) : MapsTo (H.c χ) (strip S) (cylinder 0 S E) :=
  fun _ hz => ⟨hz.1,mem_univ _⟩

theorem near (hz : z ∈ strip S) (hx : H.x z ∈ χ.source) :
    ∀ᶠ w in 𝓝[strip S] z, H.x w ∈ χ.source :=
  (H.continuous z hz).eventually_mem (χ.open_source.mem_nhds hx)

theorem near_open (hz : z ∈ strip S) (hx : H.x z ∈ χ.source) :
    ∀ᶠ w in 𝓝[openStrip S] z, w ∈ openStrip S ∧ H.x w ∈ χ.source :=
  eventually_mem_nhdsWithin.and (nhdsWithin_mono z openStrip_sub (H.near hz hx))

variable (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
include hχ

theorem c_ext (hz : z ∈ strip S) (hx : H.x z ∈ χ.source) :
    ExtendsAt ∞ (strip S) z (H.c χ) :=
  ExtendsAt.pair (⟨Prod.fst,univ,isOpen_univ,mem_univ _,contDiff_fst.contDiffOn,fun _ _ => rfl⟩ :
    ExtendsAt ∞ (strip S) z (Prod.fst : ℝ × X → ℝ)) (H.chart χ hχ z hz hx)

theorem lapse_at (hz : z ∈ strip S) (hx : H.x z ∈ χ.source) :
    ExtendsAt ∞ (cylinder 0 S E) (H.c χ z) (a.lapseIn χ) := by
  by_cases h : z.1 = 0 ∨ z.1 = S
  · exact H.lapse_ext χ hχ _ (H.maps hz) h hx
  · have hi := interior_box hz h
    exact ⟨a.lapseIn χ,_,isOpen_Ioo.prod χ.open_target,⟨hi.1,χ.map_source hx⟩,a.lapse χ hχ,
      fun _ _ => rfl⟩

theorem spatial_at (hz : z ∈ strip S) (hx : H.x z ∈ χ.source) :
    ExtendsAt ∞ (cylinder 0 S E) (H.c χ z) (a.spatialIn χ) := by
  by_cases h : z.1 = 0 ∨ z.1 = S
  · exact H.spatial_ext χ hχ _ (H.maps hz) h hx
  · have hi := interior_box hz h
    exact ⟨a.spatialIn χ,_,isOpen_Ioo.prod χ.open_target,⟨hi.1,χ.map_source hx⟩,a.spatial χ hχ,
      fun _ _ => rfl⟩

/-- Composition with the chart of the face. -/
theorem pull_ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℝ × E → V}
    (hz : z ∈ strip S) (hx : H.x z ∈ χ.source)
    (hu : ExtendsAt ∞ (cylinder 0 S E) (H.c χ z) u) :
    ExtendsAt ∞ (strip S) z (fun w => u (H.c χ w)) :=
  ExtendsAt.comp (f := H.c χ) hu (H.c_ext hχ hz hx) hz (H.c_maps χ)

end Face

end Curvature.Optical.FixedFace.Traces
