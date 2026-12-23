import Curvature.Atoms.Setting.FaceCut
import Curvature.Atoms.Sheet.CutMeasure
import Curvature.Dispersive.Phase.Regularity
import Curvature.Strategy.Bootstrap.Broad

/-!
# The fixed-phase convention for the bootstrap quantities

For `st:strategyoftheproof:bootstrap`. A pair of jointly smooth signed phases on the full slab
gives the faces `{r ≤ t ≤ s, u_σ(·,ω) = v}` over all windows. They are embedded null hypersurfaces
with boundary in the two caps, their normalized generator is `ℓ = T + σ ∇u/|∇u|`, and their
measure is `n dt dA`. The regions are the signed sublevels, on which the defining function has
the outward differential `-|∇u| ℓ♭`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open DivCurl (arrayNorm)
open Angular (Sphere)

local notation "A₄" => 𝓡∂ 4

universe u

/-- The signs `±1`. -/
abbrev Sign := {σ : ℝ // σ = -1 ∨ σ = 1}

/-- One phase of sign `σ` on a framed slab. -/
abbrev Slab.Signed (S : Slab.{u}) (σ : ℝ) (w : S.M → ℝ) : Prop :=
  Coarea.SignedPhase (V := Harmonic.X) (𝓡∂ 4) S.g S.J S.t S.Leaf S.j σ w

/-- The pair of phases of the fixed-phase convention, jointly smooth in the point and the angle,
with `T u = -σ |∇u|` and `|∇u| > 0`. -/
structure Phases (S : Slab.{u}) where
  u : Sign → S.M × Sphere → ℝ
  smooth : ∀ σ, SmoothScalar ((𝓡∂ 4).prod (𝓡 2)) (u σ)
  positive : ∀ σ θ p, 0 < Coarea.slope (𝓡∂ 4) S.g S.t (fun q => u σ (q,θ)) p
  equation : ∀ σ θ p, mvfderiv (𝓡∂ 4) (fun q => u σ (q,θ)) p (normal (𝓡∂ 4) S.g S.t p) =
    -σ.val * Coarea.slope (𝓡∂ 4) S.g S.t (fun q => u σ (q,θ)) p

/-- At a fixed angle every member of the pair is a signed phase. -/
theorem Phases.signed {S : Slab.{u}} (P : Phases S) (σ : Sign) (θ : Sphere) :
    S.Signed σ fun q => P.u σ (q,θ) where
  toTemporalSlab := S.maximal.slab
  smooth_t := S.maximal.clock
  smooth_u := by
    intro p a hp
    obtain ⟨F,D,R⟩ := Dispersive.exists_rep (P.smooth σ) hp θ
    exact ⟨_,_,R.at_angle (mem_extChartAt_source θ) R.mem⟩
  sign := σ.property
  slope_pos := P.positive σ θ
  signed := P.equation σ θ

/-- The restriction of a framed slab to a window `[r,s]` is a maximal slab for the real clock,
with the given leaf structures. -/
theorem Slab.window_maximal (S : Slab.{u}) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S.τ) :
    let K := Time.Domain.closedInterval hrs
    have hK : K.carrier ⊆ S.J.carrier := Icc_subset_Icc hr hs
    let C := TimeCut.restrict S.maximal.space (K := K) hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := S.t) (K := K) (J := S.J) hK
    letI := TimeCut.leafManifold (t := S.t) (K := K) (J := S.J) hK
    MaximalSlab (C.metric S.g) K (TimeCut.restricted S.t K) r s
      (C.temporalSpace S.maximal.space hK).slab.orientation :=
  S.maximal.restriction hrs (Icc_subset_Icc hr hs)

namespace Slab.Signed

variable {S : Slab.{u}} {σ : ℝ} {w : S.M → ℝ} (h : S.Signed σ w)

include h

/-- A signed phase restricts to every prefix. -/
theorem restrict {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) :
    (S.restrict h₀ hs).Signed σ (w ∘ S.inc h₀ hs) :=
  Coarea.SignedPhase.cut (S.cutting h₀ hs) S.maximal.space (S.window h₀ hs) h

/-- The faces of a signed phase over a window `[r,s]` are null hypersurfaces with boundary in the
two caps, with generator `ℓ`, measure `n dt dA` and the section gradient of the slab. -/
theorem window_face {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ S.τ) (v : ℝ) :
    ∃ F : Face S r s, range F.map = {p | S.t p ∈ Icc r s ∧ w p = v} ∧
      (∀ q, F.null.L q = h.null.L (F.map q)) ∧
      F.null.faceMeasure.map F.map = (h.face v).restrict {p | S.t p ∈ Icc r s} ∧
      ∀ φ, SmoothScalar A₄ φ → ∀ q,
        F.null.sectionGradient (φ ∘ F.map) q = h.null.angularLength φ (F.map q) := by
  let K := Time.Domain.closedInterval hrs
  have hK : K.carrier ⊆ S.J.carrier := Icc_subset_Icc hr hs
  let C := TimeCut.restrict S.maximal.space (K := K) hK
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := S.t) (K := K) (J := S.J) hK
  letI := TimeCut.leafManifold (t := S.t) (K := K) (J := S.J) hK
  let a := Coarea.SignedPhase.cut C S.maximal.space hK h
  letI := (a.null.faceAtlas (-σ * v)).charted
  letI := (a.null.faceAtlas (-σ * v)).manifold
  letI := Coarea.sheet_countable (Coarea.oriented σ (w ∘ (Subtype.val : TimeCut.Cut S.t K → S.M)))
    (-σ * v)
  let N := a.null.nullFace a.optical C.atlas hrs rfl (-σ * v)
  let F₀ := Atoms.NullFace.of_cut C S.metric S.maximal.clock S.maximal.timelike N
  have hL (q) : F₀.L q = h.null.L q.val.val := by
    rw [← Atoms.NullFace.cut_generator C F₀ q]
    refine (congrArg (mfderiv A₄ A₄ Subtype.val q.val)
      (a.null.nullFace_L a.optical C.atlas hrs rfl (-σ * v) q)).trans ?_
    exact h.null.cut_L C S.maximal.space hK q.val
  refine ⟨⟨_,_,F₀⟩,?_,hL,?_,fun φ hφ q => ?_⟩
  · ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q.val.property,(a.level v).ge q.property⟩
    · rintro ⟨hp,hv⟩
      exact ⟨⟨⟨p,hp⟩,(a.level v).le hv⟩,rfl⟩
  · refine Eq.trans ?_ (h.null.cut_measure C S.maximal.space hK (-σ * v))
    refine congrArg (Measure.map _) ?_
    exact (Atoms.NullFace.cut_measure C F₀).symm.trans
      (a.null.nullFace_measure a.optical C.atlas hrs rfl (-σ * v))
  · rw [F₀.sectionGradient_eq hφ]
    have hz : F₀.screenGradient φ q = h.null.angular φ q.val.val :=
      F₀.screenGradient_eq (n := h.null.N q.val.val) (hL q)
    rw [hz]
    rfl

end Slab.Signed

/-- The norms and regions of the fixed-phase convention, for signed phases at all angles. The
faces are the levels over the windows `[r,τ]` with `0 ≤ r < τ`. -/
def fixedTests {S : Slab.{u}} {w : Sign → Sphere → S.M → ℝ}
    (h : ∀ σ θ, S.Signed σ.val (w σ θ)) : Tests S where
  flux := ⨆ (σ : Sign) (θ : Sphere) (v : ℝ) (r ∈ Ico 0 S.τ),
    eLpNorm (fun p => arrayNorm (S.RL p ((h σ θ).null.L p))) 2
      (((h σ θ).face v).restrict {p | S.t p ∈ Icc r S.τ})
  angular φ := ⨆ (σ : Sign) (θ : Sphere) (v : ℝ) (r ∈ Ico 0 S.τ),
    eLpNorm ((h σ θ).null.angularLength φ) 2
      (((h σ θ).face v).restrict {p | S.t p ∈ Icc r S.τ})
  energy φ := ⨆ t ∈ Icc 0 S.τ, S.slice 2 (S.len (S.grad fun _ : Unit => φ)) t
  regions := {Ω | ∃ a, 0 < a ∧ a ≤ S.τ ∧ (Ω = S.cut a ∨ ∃ (σ : Sign) (θ : Sphere) (v : ℝ),
    Ω = {p ∈ S.cut a | -σ.val * w σ θ p ≤ -σ.val * v})}
  covered := True

end Curvature.Strategy
