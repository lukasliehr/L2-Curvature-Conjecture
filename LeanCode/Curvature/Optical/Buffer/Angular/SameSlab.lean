import Curvature.Optical.FixedFace.Broad.Observer
import Curvature.Optical.PhaseSlab.SliceConnection

/-!
# Normal slabs and phases with the same values on the closed slab

For `st:fb093-1:angular-prefix`. The records of the common input live on one normal product, but
only the values at the times of the interval enter. Two normal slabs with the same lapse and metric
there have the same metric objects, connection and covariant derivatives at these times. Two phases
with the same values there have the same optical fields at every angle.
-/

open Set Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Slab (coord side)

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D D' : NormalSlab J E M} {p : ℝ × M} {r : ℕ}

/-- The same lapse and the same slice metrics at the times of J. -/
structure SameSlab (D D' : NormalSlab J E M) : Prop where
  lapse : ∀ p : ℝ × M, p.1 ∈ J.carrier → D.n p = D'.n p
  slices : ∀ t ∈ J.carrier, D.h t = D'.h t

/-- Equality of functions at the times of J. -/
def SameValues (J : Time.Domain) {A : Type*} (f f' : ℝ × M → A) : Prop :=
  ∀ q : ℝ × M, q.1 ∈ J.carrier → f q = f' q

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] in
theorem SameValues.coord {A : Type*} {f f' : ℝ × M → A} (h : SameValues J f f')
    (χ : OpenPartialHomeomorph M E) {z : ℝ × E} (hz : z ∈ side J.carrier E) :
    coord χ f z = coord χ f' z := h (z.1,χ.symm z.2) hz.1

omit [FiniteDimensional ℝ E] in
theorem diff_same {f f' : ℝ × M → F} (h : SameValues J f f') (hp : p.1 ∈ J.carrier) :
    diff (E := E) J f p = diff (E := E) J f' p :=
  fderivWithin_congr (fun _ hz => h.coord _ hz) (h.coord _ ⟨hp,mem_univ _⟩)

namespace SameSlab

theorem symm (h : SameSlab D D') : SameSlab D' D :=
  ⟨fun p hp => (h.lapse p hp).symm,fun t ht => (h.slices t ht).symm⟩

section Point

variable (h : SameSlab D D') (hp : p.1 ∈ J.carrier)
include h hp

theorem metric : D.metric p = D'.metric p := by
  rw [NormalSlab.metric,NormalSlab.metric,h.lapse p hp,h.slices p.1 hp]

theorem T : D.T p = D'.T p := by rw [NormalSlab.T,NormalSlab.T,h.lapse p hp]

theorem slice : D.slice p = D'.slice p := by rw [NormalSlab.slice,NormalSlab.slice,h.slices p.1 hp]

theorem length (v : E) : D.length p v = D'.length p v := by
  rw [NormalSlab.length,NormalSlab.length,h.slices p.1 hp]

theorem rate {f f' : ℝ × M → ℝ} (hf : SameValues J f f') : D.rate p f = D'.rate p f' := by
  rw [NormalSlab.rate,NormalSlab.rate,h.lapse p hp]
  exact congrArg _ (derivWithin_congr (fun s hs => hf (s,p.2) hs) (hf (p.1,p.2) hp))

theorem grad {f f' : ℝ × M → ℝ} (hf : SameValues J f f') : D.grad p f = D'.grad p f' := by
  rw [NormalSlab.grad,NormalSlab.grad,h.slices p.1 hp]
  exact congrArg (fun f : M → ℝ => gradient 𝓘(ℝ,E) (D'.h p.1) f p.2)
    (funext fun x => hf (p.1,x) hp)

theorem observer : PhaseSlab.observer D p = PhaseSlab.observer D' p := by
  rw [PhaseSlab.observer,PhaseSlab.observer,h.metric hp,h.T hp]

theorem vsize (X : ℝ × E) : PhaseSlab.vsize D p X = PhaseSlab.vsize D' p X := by
  rw [PhaseSlab.vsize,PhaseSlab.vsize,h.observer hp]

theorem size {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : (ℝ × E) [×r]→L[ℝ] V) : PhaseSlab.size D p T = PhaseSlab.size D' p T := by
  have h₁ := PhaseSlab.observerBasis_ortho D hp
  rw [h.observer hp] at h₁
  exact Sequence.Bundle.formNorm_independent h₁ (PhaseSlab.observerBasis_ortho D' hp) _

end Point

variable (h : SameSlab D D')
include h

theorem metricIn (χ : OpenPartialHomeomorph M E) {z : ℝ × E} (hz : z ∈ side J.carrier E) :
    D.metricIn χ z = D'.metricIn χ z := by
  have hn : D.n (z.1,χ.symm z.2) = D'.n (z.1,χ.symm z.2) := h.lapse _ hz.1
  rw [NormalSlab.metricIn,NormalSlab.metricIn,NormalSlab.lapseIn,NormalSlab.lapseIn,
    NormalSlab.spatialIn,NormalSlab.spatialIn,hn,h.slices _ hz.1]

theorem ΓIn (χ : OpenPartialHomeomorph M E) {z : ℝ × E} (hz : z ∈ side J.carrier E) :
    D.ΓIn χ z = D'.ΓIn χ z := by
  rw [NormalSlab.ΓIn,NormalSlab.ΓIn,h.metricIn χ hz,
    fderivWithin_congr (fun _ hw => h.metricIn χ hw) (h.metricIn χ hz)]

theorem cov (hp : p.1 ∈ J.carrier) {Y Y' : ℝ × M → ℝ × E} (hY : SameValues J Y Y') :
    D.cov p Y = D'.cov p Y' := by
  have hz : coords (chartAt E p.2) p ∈ side J.carrier E := ⟨hp,mem_univ _⟩
  have hr : ∀ z ∈ side J.carrier E, rep (chartAt E p.2) Y z = rep (chartAt E p.2) Y' z :=
    fun z hz => congrArg _ (hY (z.1,_) hz.1)
  rw [NormalSlab.cov,NormalSlab.cov,covIn,covIn,h.ΓIn _ hz,fderivWithin_congr hr (hr _ hz),
    hr _ hz]

theorem covT [IsManifold 𝓘(ℝ,E) ∞ M] (hp : p.1 ∈ J.carrier)
    {T T' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : SameValues J T T') : D.covT p T = D'.covT p T' := by
  have hz : coords (preferred (E := E) p) p ∈ side J.carrier E := ⟨hp,mem_univ _⟩
  have hr : ∀ z ∈ side J.carrier E, repT (preferred (E := E) p) T z =
      repT (preferred (E := E) p) T' z := fun z hz => congrArg _ (hT (z.1,_) hz.1)
  rw [NormalSlab.covT,NormalSlab.covT,covTIn,covTIn,h.ΓIn _ hz,fderivWithin_congr hr (hr _ hz),
    hr _ hz]

theorem k (hp : p.1 ∈ J.carrier) : D.k p = D'.k p := by
  rw [NormalSlab.k,NormalSlab.k,h.metric hp,h.cov hp fun q hq => h.T hq]

theorem covE (hp : p.1 ∈ J.carrier) {Y Y' : ℝ × M → E} (hY : SameValues J Y Y') :
    PhaseSlab.covE D p Y = PhaseSlab.covE D' p Y' := by
  rw [PhaseSlab.covE,PhaseSlab.covE,h.cov hp fun q hq => congrArg (Prod.mk (0:ℝ)) (hY q hq)]

end SameSlab

/-! ### Phases -/

variable {G A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] {O : Set A} {P : PositivePhase D G O} {P' : PositivePhase D' G O}

/-- Two phases with the same values at the times of J on slabs with the same metric. -/
structure SamePhase (P : PositivePhase D G O) (P' : PositivePhase D' G O) : Prop where
  slab : SameSlab D D'
  phase : ∀ t ∈ J.carrier, ∀ x θ, P.u (t,x,θ) = P'.u (t,x,θ)

namespace SamePhase

variable (h : SamePhase P P')
include h

theorem symm : SamePhase P' P := ⟨h.slab.symm,fun t ht x θ => (h.phase t ht x θ).symm⟩

section Point

variable (hp : p.1 ∈ J.carrier) (θ : A)
include hp

theorem gradU : P.gradU p θ = P'.gradU p θ := h.slab.grad hp fun q hq => h.phase q.1 hq q.2 θ

theorem b : P.b p θ = P'.b p θ :=
  congrArg (·⁻¹) (h.slab.rate hp fun q hq => h.phase q.1 hq q.2 θ)

theorem N : P.N p θ = P'.N p θ := by
  rw [PositivePhase.N,PositivePhase.N,h.b hp,h.gradU hp]

theorem L : P.L p θ = P'.L p θ := by
  rw [PositivePhase.L,PositivePhase.L,h.N hp,h.slab.T hp]

theorem B : P.B p θ = P'.B p θ := by
  rw [PositivePhase.B,PositivePhase.B,h.N hp,h.slab.T hp]

theorem jet : P.jet p θ = P'.jet p θ := by
  have h₁ := h.slab.cov hp (fun q hq => h.slab.T hq)
  have h₂ := h.slab.cov hp (fun q hq => h.L hq θ)
  have h₃ := diff_same (E := E) (f := P.logn) (f' := P'.logn)
    (fun q hq => congrArg Real.log (h.slab.lapse q hq)) hp
  have h₄ := diff_same (E := E) (f := P.logb θ) (f' := P'.logb θ)
    (fun q hq => congrArg Real.log (h.b hq θ)) hp
  rw [PositivePhase.jet,PositivePhase.jet,h.slab.metric hp,h.slab.T hp,h.N hp,h₁,h₂,h₃,h₄]

theorem proj : P.proj p θ = P'.proj p θ := by
  rw [PositivePhase.proj,PositivePhase.proj,h.jet hp]

theorem plane : P.plane p θ = P'.plane p θ := by
  rw [PositivePhase.plane,PositivePhase.plane,h.slab.metric hp,h.slab.T hp,h.N hp]

theorem screenPair (e : Bel.Null.Index → ℝ × E) : P.ScreenPair p θ e ↔ P'.ScreenPair p θ e := by
  constructor <;> intro H
  · exact ⟨fun a => h.plane hp θ ▸ H.mem a,fun a c => h.slab.metric hp ▸ H.pair a c⟩
  · exact ⟨fun a => h.plane hp θ ▸ H.mem a,fun a c => h.slab.metric hp ▸ H.pair a c⟩

open Classical in
theorem size (T : (ℝ × E) [×r]→L[ℝ] ℝ) : P.size p θ T = P'.size p θ T := by
  have hs : P.ScreenPair p θ = P'.ScreenPair p θ :=
    funext fun e => propext (h.screenPair hp θ e)
  have he : P.somePair p θ = P'.somePair p θ :=
    congrArg (fun Q : (Bel.Null.Index → ℝ × E) → Prop =>
      if h : ∃ e, Q e then h.choose else 0) hs
  rw [PositivePhase.size,PositivePhase.size,he]

theorem gradP {f f' : ℝ × M → ℝ} (hf : SameValues J f f') : P.gradP θ f p = P'.gradP θ f' p := by
  rw [PositivePhase.gradP,PositivePhase.gradP,diff_same hf hp,h.proj hp]

theorem W (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.W p θ ϑ = P'.W p θ ϑ := by
  rw [PositivePhase.W,PositivePhase.W,funext fun ν => h.N hp ν]

theorem bdot (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.bdot p θ ϑ = P'.bdot p θ ϑ := by
  rw [PositivePhase.bdot,PositivePhase.bdot,funext fun ν => h.b hp ν]

theorem dang (T : A → (ℝ × E) [×r]→L[ℝ] ℝ) (ϑ : TangentSpace 𝓘(ℝ,G) θ) :
    P.dang p T θ ϑ = P'.dang p T θ ϑ := by
  have he : (fun ν => AngularGeometry.pull (P.proj p ν) (T ν)) =
      fun ν => AngularGeometry.pull (P'.proj p ν) (T ν) :=
    funext fun ν => by rw [h.proj hp ν]
  rw [PositivePhase.dang,PositivePhase.dang,h.proj hp,he]

theorem dchi (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.dchi p θ ϑ = P'.dchi p θ ϑ := by
  have he : (fun ν => two (P.jet p ν).chi) = fun ν => two (P'.jet p ν).chi :=
    funext fun ν => by rw [h.jet hp ν]
  rw [PositivePhase.dchi,PositivePhase.dchi,PositivePhase.dang₂,PositivePhase.dang₂,h.dang hp,he]

theorem dzeta (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.dzeta p θ ϑ = P'.dzeta p θ ϑ := by
  have he : (fun ν => one (P.jet p ν).zeta) = fun ν => one (P'.jet p ν).zeta :=
    funext fun ν => by rw [h.jet hp ν]
  rw [PositivePhase.dzeta,PositivePhase.dzeta,PositivePhase.dang₁,PositivePhase.dang₁,
    h.dang hp,he]

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem DP {T T' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : SameValues J T T') (X : ℝ × E) :
    P.DP θ T p X = P'.DP θ T' p X := by
  rw [PositivePhase.DP,PositivePhase.DP,h.proj hp,h.slab.covT hp fun q hq => by
    rw [h.proj hq,hT q hq]]

theorem nabla {T T' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : SameValues J T T') :
    P.nabla θ T p = P'.nabla θ T' p := by
  rw [PositivePhase.nabla,PositivePhase.nabla,h.proj hp,h.slab.covT hp fun q hq => by
    rw [h.proj hq,hT q hq]]

end Point

end SamePhase

end Curvature.Optical.Buffer
