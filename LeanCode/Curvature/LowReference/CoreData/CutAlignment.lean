import Curvature.Dispersive.TwoPoint.Basic
import Curvature.LowReference.Prefix.Faces
import Curvature.ProductSlab.PullbackPhase
import Curvature.Strichartz.FixedFace.CutLabels

/-!
# Dispersion and alignment on the full cut

For the second conclusion of `st:fd180-2:core`. The null lapse, the unit normal and its angular
differential of a phase family are natural under a map with smooth local extensions, invertible
differential and the pulled back metric. Hence the conditions (D1)–(D5) and the alignment pass to
the pulled back family with the same numbers. The full cut of the product of a wave record is the
product itself with the charts of a framed maximal slab at the caps, so `v_σ = σu_σ` satisfies
(D1)–(D5) at `1/800` and is aligned at `1/2400` there.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.CapBands

open Angular (Space Sphere planeAt)
open Coarea (vectorLength)
open Dispersive (Aligned PhaseFamily Target angularD angularGradient angularLength)
open ProductSlab (Etale)

section Pullback

variable {E V H M E' V' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace M']
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {g : BilinearField I M} {J J' : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {P' : J' → Type*} [∀ r, TopologicalSpace (P' r)] [∀ r, ChartedSpace V' (P' r)]
    {j : ∀ r, P r → M} {j' : ∀ r, P' r → M'} {o : DivCurl.TimeOrientation I g}
    {u : M × Sphere → ℝ} {Φ : M' → M} {o' : DivCurl.TimeOrientation I' (inducedField I' I Φ g)}
    (e : Etale I' I Φ) (h : PhaseFamily (V := V) I g J t P j o u)
    (h' : PhaseFamily (V := V') I' (inducedField I' I Φ g) J' (t ∘ Φ) P' j' o'
      (fun w => u (Φ w.1,w.2)))
include e

theorem pull_Tu (p : M') (θ : Sphere) : h'.Tu p θ = h.Tu (Φ p) θ :=
  (e.deriv (h.smooth_at θ).mdifferentiable p _).trans
    (congrArg (mvfderiv I (fun q => u (q,θ)) (Φ p))
      (e.normal h.metric.toSmoothMetric h.smooth_clock p))

theorem pull_b (p : M') (θ : Sphere) : h'.b p θ = h.b (Φ p) θ :=
  congrArg (fun x => -x⁻¹) (pull_Tu e h h' p θ)

/-- The map carries the unit normals of the pulled back family to the original ones. -/
theorem pull_N (p : M') (θ : Sphere) : mfderiv I' I Φ p (h'.N p θ) = h.N (Φ p) θ := by
  rw [PhaseFamily.N,map_smul,pull_b e h h']
  exact congrArg (h.b (Φ p) θ • ·)
    (e.sliceGradient h.metric.toSmoothMetric h.smooth_clock (h.smooth_at θ) p)

/-- The angular differential of the unit normal is natural. -/
theorem pull_dN (p : M') (θ : Sphere) (v : planeAt θ) :
    mfderiv I' I Φ p (h'.dN p θ v) = h.dN (Φ p) θ v := by
  let L := e.push p
  let B : E →L[ℝ] E' := L.symm.toContinuousLinearMap
  let f : Sphere → E := h.N (Φ p)
  have he : (h'.N p : Sphere → E') = B ∘ f := funext fun θ => by
    have hn := pull_N e h h' p θ
    rw [← e.push_apply] at hn
    exact (L.symm_apply_eq.mpr hn.symm).symm
  have hc := Dispersive.angularD_comp (A := B) B.differentiableAt
    ((h.N_angle (Φ p) θ).mdifferentiableAt (by simp)) v
  rw [ContinuousLinearMap.fderiv] at hc
  have hh : angularD (F := E') (h'.N p) θ v = B (angularD f θ v) :=
    (congrArg (fun q : Sphere → E' => angularD q θ v) he).trans hc
  exact (congrArg (mfderiv I' I Φ p) hh).trans (e.push_symm p _)

variable {h h'} {K K' : Set ℝ} {ε δ : ℝ} (hK : K' ⊆ K)
include hK

theorem pull_D1 (H : h.D1 K) : h'.D1 K' := fun p hp => by
  have hn := H (Φ p) (hK hp)
  rw [PhaseFamily.n] at hn ⊢
  rwa [e.lapse h.metric.toSmoothMetric h.smooth_clock]

theorem pull_D2 (H : h.D2 K ε) : h'.D2 K' ε := fun p hp θ => by
  have hb : h'.b p = h.b (Φ p) := funext (pull_b e h h' p)
  have hn := H (Φ p) (hK hp) θ
  rw [PhaseFamily.D2At,PhaseFamily.db] at hn ⊢
  rwa [hb]

theorem pull_D3 (H : h.D3 K ε) : h'.D3 K' ε := fun p hp θ v w => by
  have hn := H (Φ p) (hK hp) θ v w
  rw [PhaseFamily.Gram] at hn ⊢
  rwa [inducedField_apply,pull_dN e h h',pull_dN e h h']

theorem pull_D4 (H : h.D4 K ε) : h'.D4 K' ε := fun p hp θ ν => by
  have hn := H (Φ p) (hK hp) θ ν
  have hv : vectorLength (inducedField I' I Φ g) (h'.N p θ - h'.N p ν) =
      vectorLength g (h.N (Φ p) θ - h.N (Φ p) ν) := by
    rw [vectorLength,inducedField_apply,map_sub,pull_N e h h',pull_N e h h']
    rfl
  rwa [hv]

omit e in
/-- The optical maps are charts if the map identifies the slices. -/
theorem pull_D5 (hs : ∀ r : J', ∃ s : J, s.val = r.val ∧
    ∃ c : P' r ≃ₘ^∞⟮𝓘(ℝ,V'),𝓘(ℝ,V)⟯ P s, ∀ z, j s (c z) = Φ (j' r z)) (H : h.D5 K) :
    h'.D5 K' := fun r hr θ => by
  obtain ⟨s,hs,c,hc⟩ := hs r
  obtain ⟨f,hf⟩ := H s (hs ▸ hK hr) θ
  refine ⟨c.trans f,funext fun z => ?_⟩
  refine (congrFun hf (c z)).trans ?_
  change WithLp.toLp 2 (u (j s (c z),θ),angularGradient (fun ν => u (j s (c z),ν)) θ) =
    WithLp.toLp 2 (u (Φ (j' r z),θ),angularGradient (fun ν => u (Φ (j' r z),ν)) θ)
  rw [hc]

/-- The alignment passes to the pulled back family with the isometries `(dΦ)⁻¹Q`. -/
theorem pull_aligned (hc : K'.OrdConnected) (hs : K' ⊆ J'.carrier) (A : Aligned h K δ) :
    Aligned h' K' δ where
  interval := hc
  subset := hs
  pos := A.pos
  small := A.small
  isometry p hp := by
    obtain ⟨Q,h₁,h₂,h₃⟩ := A.isometry (Φ p) (hK hp)
    let R : TangentSpace I (Φ p) →L[ℝ] TangentSpace I' p :=
      (e.push p).symm.toContinuousLinearMap
    have hR (w : TangentSpace I (Φ p)) : mfderiv I' I Φ p (R w) = w := e.push_symm p w
    refine ⟨R.comp Q,fun x => ?_,fun x y => ?_,fun θ => ?_⟩
    · refine (e.deriv h.smooth_clock.mdifferentiable p _).trans ?_
      exact (congrArg (mvfderiv I t (Φ p)) (hR (Q x))).trans (h₁ x)
    · rw [inducedField_apply]
      exact (congrArg₂ (fun v w => g (Φ p) v w) (hR (Q x)) (hR (Q y))).trans (h₂ x y)
    · have e₁ : vectorLength (inducedField I' I Φ g) (h'.N p θ - R.comp Q θ.val) =
          vectorLength g (h.N (Φ p) θ - Q θ.val) := by
        have hd : mfderiv I' I Φ p (h'.N p θ - R.comp Q θ.val) = h.N (Φ p) θ - Q θ.val := by
          rw [map_sub,pull_N e h h']
          exact congrArg (h.N (Φ p) θ - ·) (hR _)
        exact congrArg (vectorLength g) hd
      have e₂ : angularLength (inducedField I' I Φ g)
          (h'.dN p θ - (R.comp Q).comp (planeAt θ).subtypeL) =
            angularLength g (h.dN (Φ p) θ - Q.comp (planeAt θ).subtypeL) := by
        refine iSup_congr fun v => ?_
        have hd : mfderiv I' I Φ p
            ((h'.dN p θ - (R.comp Q).comp (planeAt θ).subtypeL) v.val) =
              (h.dN (Φ p) θ - Q.comp (planeAt θ).subtypeL) v.val := by
          rw [sub_apply,map_sub,pull_dN e h h']
          exact congrArg (h.dN (Φ p) θ v.val - ·) (hR _)
        exact congrArg (vectorLength g) hd
      rw [e₁,e₂]
      exact h₃ θ

end Pullback

section Record

open Initial.Annulus (Parameters)
open NormalRecord (Low Multipliers Record WaveChoices WaveRecord)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Strichartz.FixedFace (NormalLabels cutLabels cut_normalLabels slabPhase)
open TimeCut (Cut restricted)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] Optical.ReferenceCut.leafCharts Optical.ReferenceCut.leafManifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {w : WaveChoices L} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The points `(t,x)` of the full cut are normal labels for the labelled product of the record. -/
theorem record_labels :
    let K := Time.Domain.closedInterval N.uniform.length
    let C := N.uniform.cutting N.uniform.length Subset.rfl
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
      Subset.rfl
    letI := TimeCut.leafManifold (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
      Subset.rfl
    NormalLabels (N.uniform.framed_slab N.uniform.length Subset.rfl)
      N.datum.geometry.labelled.toFramed
      (cutLabels N.uniform N.datum.geometry.labelled.toFramed) :=
  cut_normalLabels N.uniform N.datum.geometry.labelled.toFramed fun _ _ => rfl

variable {N}

/-- On the full cut the phase `v_σ = σu_σ` satisfies (D1)–(D5) at `1/800` and is aligned at
`1/2400`. -/
theorem cut_dispersion (H : WaveRecord w N) (σ : Sign) :
    let K := Time.Domain.closedInterval N.uniform.length
    let C := N.uniform.cutting N.uniform.length Subset.rfl
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
      Subset.rfl
    letI := TimeCut.leafManifold (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
      Subset.rfl
    let F := N.uniform.framed_slab N.uniform.length Subset.rfl
    ∀ U : Strichartz.Phase (𝓡∂ 4) (C.metric N.uniform.field)
        (restricted (cutClock N.uniform.times) K) σ.val
        (slabPhase N.datum.geometry.labelled
          (cutLabels N.uniform N.datum.geometry.labelled.toFramed) σ),
      (U.family F.slab.timeSlab).D1 K.carrier ∧
      (U.family F.slab.timeSlab).D2 K.carrier (1/800) ∧
      (U.family F.slab.timeSlab).D3 K.carrier (1/800) ∧
      (U.family F.slab.timeSlab).D4 K.carrier (1/800) ∧
      (U.family F.slab.timeSlab).D5 K.carrier ∧
      Aligned (U.family F.slab.timeSlab) K.carrier (1/2400) := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
    Subset.rfl
  letI := TimeCut.leafManifold (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
    Subset.rfl
  intro F U
  let e := C.etale N.uniform.space.slab.dimension
  have h := N.family σ
  have h' := U.family F.slab.timeSlab
  have hK : K.carrier ⊆ Icc 0 N.S := Subset.rfl
  have hd := H.dispersive σ
  refine ⟨pull_D1 e (h := h) (h' := h') hK hd.lapse,pull_D2 e (h := h) (h' := h') hK hd.phase,
    pull_D3 e (h := h) (h' := h') hK hd.gram,pull_D4 e (h := h) (h' := h') hK hd.normals,
    pull_D5 (h := h) (h' := h') hK (fun r => ?_) hd.charts,
    pull_aligned e (h := h) (h' := h') hK hd.interval Subset.rfl (H.aligned σ)⟩
  let s : N.uniform.times := ⟨r.val,r.property⟩
  refine ⟨s,rfl,(TimeCut.leafDiffeomorph (t := cutClock N.uniform.times) (K := K)
    (J := N.uniform.times) Subset.rfl r).trans (Optical.ReferenceCut.leafDiffeo s),fun z => ?_⟩
  exact Prod.ext (Subtype.ext z.property.symm) rfl

end Record

end Curvature.LowReference.CapBands
