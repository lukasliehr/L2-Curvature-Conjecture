import Curvature.TransportCap.Bounds
import Curvature.TransportCap.Volume
import Curvature.TransportCap.Face

/-!
# The product and the smooth family of functions

The geometric part of Definition `st:fm139-1:cap-data`, a normal product over `[0,S]` with a
function `u` on the product with the sphere, smooth up to the included times. No equation is
assumed for `u`, only the bounds of `b_ω = |∇u_ω|⁻¹`. They give a regular function at every angle
and the coarea inequality `dV ≤ (5/4) ds dt dA_t`. An optical slab gives such a family.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere ChartPlane σ)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.Slab (side coord)
open Optical.ClosedData (coords)

section Joint

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {u : ℝ × M → Sphere → ℝ}

variable (J E) in
/-- A function on `J × Σ × S²` which is smooth up to the included endpoints, in the charts of the
slice and of the sphere. -/
def JointSmooth (u : ℝ × M → Sphere → ℝ) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ ψ ∈ maximalAtlas 𝓘(ℝ,ChartPlane) ∞ Sphere,
    ContDiffOn ℝ ∞ (fun q : (ℝ × E) × ChartPlane => coord χ (fun p => u p (ψ.symm q.2)) q.1)
      (region J χ ×ˢ ψ.target)

namespace JointSmooth

/-- At a fixed angle the function is smooth on the slab. -/
theorem at_angle (h : JointSmooth J E u) (θ : Sphere) : SmoothFunction J E fun p => u p θ :=
  fun χ hχ => by
  let ψ := chartAt ChartPlane θ
  have hθ : θ ∈ ψ.source := mem_chart_source _ θ
  refine ((h χ hχ ψ (chart_mem_maximalAtlas θ)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun z hz => mk_mem_prod hz (ψ.map_source hθ)).congr fun z _ => ?_
  change u (z.1,χ.symm z.2) θ = u (z.1,χ.symm z.2) (ψ.symm (ψ θ))
  rw [ψ.left_inv hθ]

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The function is jointly continuous, up to the included times. -/
theorem continuousOn (h : JointSmooth J E u) :
    ContinuousOn (Function.uncurry u) (space J M ×ˢ univ) := by
  rintro ⟨p,θ⟩ ⟨⟨hp,-⟩,-⟩
  let χ := chartAt E p.2
  let ψ := chartAt ChartPlane θ
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas _
  have hψ : ψ ∈ maximalAtlas 𝓘(ℝ,ChartPlane) ∞ Sphere := chart_mem_maximalAtlas _
  have hx : p.2 ∈ χ.source := mem_chart_source E p.2
  have hθ : θ ∈ ψ.source := mem_chart_source _ θ
  let c (q : (ℝ × M) × Sphere) : (ℝ × E) × ChartPlane := (coords χ q.1,ψ q.2)
  have hc : ContinuousAt c (p,θ) := by
    have h1 : ContinuousAt (coords χ) p := continuousAt_fst.prodMk
      ((χ.continuousAt hx).comp continuousAt_snd)
    exact ContinuousAt.prodMk (ContinuousAt.comp (g := coords χ) (f := Prod.fst) (x := (p,θ))
      h1 continuousAt_fst) (ContinuousAt.comp (g := ψ) (f := Prod.snd) (x := (p,θ))
        (ψ.continuousAt hθ) continuousAt_snd)
  let U : Set ((ℝ × M) × Sphere) := (univ ×ˢ χ.source) ×ˢ ψ.source
  have hn : U ∈ 𝓝 (p,θ) := ((isOpen_univ.prod χ.open_source).prod ψ.open_source).mem_nhds
    ⟨⟨mem_univ _,hx⟩,hθ⟩
  have hm : MapsTo c ((space J M ×ˢ univ) ∩ U) (region J χ ×ˢ ψ.target) := fun q hq =>
    ⟨mem_region.mpr ⟨hq.1.1.1,χ.map_source hq.2.1.2⟩,ψ.map_source hq.2.2⟩
  let g (q : (ℝ × E) × ChartPlane) : ℝ := coord χ (fun p => u p (ψ.symm q.2)) q.1
  have he {q : (ℝ × M) × Sphere} (hq : q ∈ (space J M ×ˢ univ) ∩ U) :
      Function.uncurry u q = (g ∘ c) q := by
    change u q.1 q.2 = u (q.1.1,χ.symm (χ q.1.2)) (ψ.symm (ψ q.2))
    rw [ψ.left_inv hq.2.2,χ.left_inv hq.2.1.2]
  have h0 : (p,θ) ∈ (space J M ×ˢ univ) ∩ U :=
    ⟨⟨⟨hp,mem_univ _⟩,mem_univ _⟩,⟨mem_univ _,hx⟩,hθ⟩
  have h1 : ContinuousWithinAt (g ∘ c) ((space J M ×ˢ univ) ∩ U) (p,θ) :=
    ContinuousWithinAt.comp (g := g) (f := c) (x := (p,θ)) (t := region J χ ×ˢ ψ.target)
      ((h χ hχ ψ hψ).continuousOn _ (hm h0)) hc.continuousWithinAt hm
  exact (h1.congr (fun q hq => he hq) (he h0)).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hn)

theorem borel [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (h : JointSmooth J E u) :
    Measurable ((space J M ×ˢ univ).restrict (Function.uncurry u)) :=
  (continuousOn_iff_continuous_restrict.mp h.continuousOn).measurable

end JointSmooth

/-- The phase of an optical family over the whole sphere is jointly smooth. -/
theorem joint_phase [FiniteDimensional ℝ E] {D : NormalSlab J E M}
    (P : PositivePhase D ChartPlane (univ : Set Sphere)) :
    JointSmooth J E fun p θ => P.phase θ p := fun χ hχ ψ hψ => by
  refine (P.smooth_uIn hχ hψ).mono fun q hq => ⟨⟨hq.1.1,hq.1.2⟩,hq.2,mem_univ _⟩

end Joint

variable {S : ℝ} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- The product `[0,S] × Σ` with `S ≤ 1`, `1/2 ≤ n ≤ 1` and a smooth function `u` on the product
with the sphere such that `1/2 ≤ b_θ = |∇u_θ|⁻¹ ≤ 5/4`. -/
structure Family (S : ℝ) (E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] where
  height : 0 < S
  height_le : S ≤ 1
  slab : NormalSlab (Time.Domain.closedInterval height) E M
  n_mem : ∀ p : ℝ × M, p.1 ∈ Icc 0 S → slab.n p ∈ Icc (1/2 : ℝ) 1
  u : ℝ × M → Sphere → ℝ
  smooth_u : JointSmooth (Time.Domain.closedInterval height) E u
  b_mem : ∀ p : ℝ × M, p.1 ∈ Icc 0 S → ∀ θ, lapse slab (fun q => u q θ) p ∈ Icc (1/2 : ℝ) (5/4)

namespace Family

variable (d : Family S E M) {θ : Sphere} {p : ℝ × M}

/-- The function `u_θ`. -/
def phase (θ : Sphere) (p : ℝ × M) : ℝ := d.u p θ

/-- The factor `b_θ = |∇u_θ|⁻¹`. -/
def b (p : ℝ × M) (θ : Sphere) : ℝ := lapse d.slab (d.phase θ) p

/-- The time domain `[0,S]`. -/
abbrev J : Time.Domain := Time.Domain.closedInterval d.height

theorem b_range (hp : p.1 ∈ Icc 0 S) (θ : Sphere) : d.b p θ ∈ Icc (1/2 : ℝ) (5/4) :=
  d.b_mem p hp θ

theorem b_ne (hp : p.1 ∈ Icc 0 S) (θ : Sphere) : d.slab.grad p (d.phase θ) ≠ 0 := fun h => by
  have h1 := (d.b_mem p hp θ).1
  have h2 : d.slab.length p (d.slab.grad p (d.phase θ)) = 0 := by
    have hz : d.slab.slice p (d.slab.grad p (d.phase θ)) (d.slab.grad p (d.phase θ)) = 0 :=
      (congrArg (fun w : E => d.slab.slice p w w) h).trans (map_zero (d.slab.slice p 0))
    exact (congrArg Real.sqrt hz).trans Real.sqrt_zero
  have h3 : lapse d.slab (fun q => d.u q θ) p = 0 := (congrArg (·⁻¹) h2).trans inv_zero
  rw [h3] at h1
  norm_num at h1

/-- At every angle the function is regular on the slab. -/
theorem regular (θ : Sphere) : Regular d.slab (d.phase θ) :=
  ⟨d.smooth_u.at_angle θ,fun _ hp => d.b_ne hp θ⟩

section Measures

variable [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E]

/-- The spacetime volume `dV = n dt dμ_t`. -/
def dV : Measure (ℝ × M) := slabVolume d.slab

/-- The measure `dt dA_t` on the face `H_{s,θ}`. -/
def face (s : ℝ) (θ : Sphere) : Measure (ℝ × M) := TransportCap.face d.slab (d.phase θ) s

/-- The equality of fields almost everywhere for `dV`. It is the equality of signed caps. -/
def Same {Z : Type*} (X Y : ℝ × M → Z) : Prop := X =ᵐ[d.dV] Y

instance : SigmaFinite d.dV := volume_sigmaFinite d.slab

/-- The spacetime volume is carried by the slab. -/
theorem dV_compl : d.dV (space d.J M)ᶜ = 0 := by
  rw [dV,slabVolume_eq]
  exact withDensity_absolutelyContinuous _ _ (flatVolume_compl d.slab)

theorem face_mem (s : ℝ) (θ : Sphere) : ∀ᵐ p ∂d.face s θ, p.1 ∈ Icc 0 S ∧ d.u p θ = s :=
  face_ae (d.regular θ) s

/-- The coarea formula `dV = n b_θ dt dA_t ds`. -/
theorem coarea (θ : Sphere) {f : ℝ × M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂d.dV =
      ∫⁻ s, ∫⁻ p, f p * ENNReal.ofReal (d.slab.n p * d.b p θ) ∂d.face s θ :=
  coarea_face (d.regular θ) hf

/-- The coarea inequality with the numerical factor `n b_θ ≤ 5/4`. -/
theorem coarea_le (θ : Sphere) {f : ℝ × M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂d.dV ≤ ENNReal.ofReal (5/4) * ∫⁻ s, ∫⁻ p, f p ∂d.face s θ := by
  rw [d.coarea θ hf,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  rw [← lintegral_const_mul _ hf]
  refine lintegral_mono_ae ((d.face_mem s θ).mono fun p hp => ?_)
  rw [mul_comm]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 := d.n_mem p hp.1
  have h2 := d.b_range hp.1 θ
  calc d.slab.n p * d.b p θ ≤ 1 * (5/4) :=
        mul_le_mul h1.2 h2.2 (by linarith [h2.1]) zero_le_one
    _ = 5/4 := one_mul _

end Measures

/-- The family of a smooth optical slab with these bounds of the two lapses. -/
def ofOptical {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] (O : OpticalSlab S M)
    (hS : S ≤ 1) (hn : ∀ p : ℝ × M, p.1 ∈ Icc 0 S → O.slab.n p ∈ Icc (1/2 : ℝ) 1)
    (hb : ∀ p : ℝ × M, p.1 ∈ Icc 0 S → ∀ θ, O.phase.b p θ ∈ Icc (1/2 : ℝ) (5/4)) :
    Family S Space M where
  height := O.pos
  height_le := hS
  slab := O.slab
  n_mem := hn
  u p θ := O.phase.phase θ p
  smooth_u := joint_phase O.phase
  b_mem p hp θ := by
    have h := lapse_phase O.phase (p := p) hp (mem_univ θ)
    exact h ▸ hb p hp θ

end Family

end Curvature.TransportCap
