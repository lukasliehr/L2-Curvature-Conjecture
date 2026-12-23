import Curvature.Aggregation.Prepared.Sectors

/-!
# The fields of the angular and buffered estimates on a prefix

Definition `st:angular:sectors`, its assertions in the notation of the signed prefix. The cap, the
seed and the actual size are the ones of the prefix, with the flat pair and the affine seed at
`ε = 0`, and the initial lapse solves its equation on the normalized physical pair. The normalized
chart and the isometries at `1/2400` hold for both increasing branches. The scalar `b⁻¹τ` of the
angular estimates is `-c`. The shear split, the cutoff torsion and the increments of `τ,χ,d` are
bounded in the own faces, sections and volumes of the prefix.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.SectorDatum

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Elliptic.ScalarChart (tensorSquare)
open Initial.Annulus (CutoffInput Parameters)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab aperture coefMatrix diff_same mapNorm)
open Optical.InitialCap (angularThreshold chart_metric physicalThreshold)
open Optical.NormalData (Sign minus plus)
open Optical.PhaseSlab (chiHat)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : OpticalChoices p} {S η h : ℝ} {X : SignedPrefix C.toPrefixChoices S η}
    (D : SectorDatum C X h) {T : AngularTests}

/-! ### Sizes and the initial data -/

/-- The actual size of the buffer is the original unit-ball size `ε` of the prefix. It satisfies
`0 ≤ ε ≤ η` and the two cap thresholds, `h_br ≤ min(1/1000,h_s)` and `η ≤ η_ph ≤ η_b`, `η ≤ η_s`. -/
theorem sizes : D.input.buffer.cap.d.η.toReal = X.inputSize ∧ X.inputSize ∈ Icc 0 η ∧
    X.inputSize ≤ min (angularThreshold C.assembly.seed) (physicalThreshold C.assembly.seed) ∧
    h ∈ Icc 0 (min (1/1000) C.assembly.hs) ∧ η ≤ C.assembly.ηs ∧ η ≤ C.assembly.ηE ∧
      C.assembly.ηE ≤ C.assembly.ηb := by
  obtain ⟨h₁,-,h₂,h₃,h₄,h₅⟩ := D.input.size_tests
  exact ⟨D.input.capValue,⟨h₁.1,h₂.1⟩,h₁.2,h₃,h₄.trans (min_le_left _ _),
    h₄.trans (min_le_right _ _),h₅⟩

/-- The buffer has `R_* = R`, `ι = χ₀` and the seed of the prefix. At time zero the pair of the
prefix is the normalized physical pair of `(O,g_in,qk_in)`, and `u₋` is the glued seed. -/
theorem common : (C.assembly.R = C.R ∧ C.assembly.ι = C.χ₀ ∧
      C.assembly.seed = C.preparation.seed) ∧
    (∀ x : Space, coefMatrix (X.datum.slab.slice (0,x)) = X.signedCap.h x ∧
      coefMatrix (X.datum.slab.k (0,x)) = X.signedCap.l x) ∧
    ∀ (x : Space) (θ : Sphere), D.input.buffer.u (0,x,θ) = X.U (x,θ) ∧
      D.input.buffer.plus (0,x,θ) = -X.U (x,-θ) := by
  have h₀ : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr X.datum.pos.le
  refine ⟨⟨C.radius_eq,C.cutoff_eq,C.seed_eq⟩,fun x => ⟨?_,?_⟩,fun x θ => ⟨?_,?_⟩⟩
  · rw [← D.slab.slice (p := (0,x)) h₀,← D.cap_eq]
    exact D.input.buffer.metric₀ x
  · rw [← D.slab.k (p := (0,x)) h₀,← D.cap_eq]
    exact D.input.buffer.second₀ x
  · exact (D.phases 0 h₀ x θ).1.trans (X.initial_fields.2.2.2.1 x θ)
  · exact (D.phases 0 h₀ x θ).2.trans (X.initial_fields.2.2.2.2.1 x θ)

include D in
/-- At the size `ε = 0` the physical and the auxiliary initial pair are `(I,0)`, and the seed is
`x·ω`. -/
theorem flat (hz : X.inputSize = 0) (x : Space) : (coefMatrix (X.datum.slab.slice (0,x)) = 1 ∧
      coefMatrix (X.datum.slab.k (0,x)) = 0) ∧ (X.signedCap.g x = 1 ∧ X.signedCap.k x = 0) ∧
    ∀ θ : Sphere, X.U (x,θ) = ⟪x,θ.val⟫ := by
  have h₀ : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr X.datum.pos.le
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := D.input.buffer.size_zero (D.input.capValue.trans hz) x
  rw [D.slab.slice (p := (0,x)) h₀] at h₁
  rw [D.slab.k (p := (0,x)) h₀] at h₂
  rw [D.cap_eq] at h₃
  exact ⟨⟨h₁,h₂⟩,h₃,fun θ => (D.common.2.2 x θ).1.symm.trans (h₄ θ)⟩

include D in
/-- The initial lapse `n₀ = n(0,·)` of the prefix is positive, tends to one at infinity and solves
`Δ_{g_ph}n₀ = |k_ph|²n₀` on the normalized physical pair. -/
theorem lapse : (∀ x : Space, 0 < X.datum.slab.n (0,x)) ∧
    Tendsto (fun x : Space => X.datum.slab.n (0,x)) (cocompact Space) (𝓝 1) ∧
    ∀ x : Space, Harmonic.laplacian (chart_metric X.signedCap).riemannian
        (fun x => X.datum.slab.n (0,x)) x =
      X.datum.slab.n (0,x) * tensorSquare (chart_metric X.signedCap) X.signedCap.l x := by
  have h₀ : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr X.datum.pos.le
  have h₁ : (fun x : Space => D.input.buffer.slab.n (0,x)) = fun x => X.datum.slab.n (0,x) :=
    funext fun x => D.slab.lapse (0,x) h₀
  have key : ∀ I : CutoffInput p, D.input.buffer.cap = I → ∀ x : Space,
      Harmonic.laplacian (chart_metric I).riemannian (fun x => D.input.buffer.slab.n (0,x)) x =
        D.input.buffer.slab.n (0,x) * tensorSquare (chart_metric I) I.l x := by
    rintro _ rfl
    exact D.input.lapse_equation
  refine ⟨fun x => (D.input.lapse_pos x).trans_eq (congrFun h₁ x),h₁ ▸ D.input.lapse_decay,
    fun x => ?_⟩
  have h₂ := key _ D.cap_eq x
  rw [h₁,congrFun h₁ x] at h₂
  exact h₂

/-! ### Charts and isometries -/

include D in
/-- The chart `(-u₋,-d_ωu₋)` of the prefix is normalized at `h_br`, with its differential bounds. -/
theorem normalized : X.comparedSlab.Normalized h :=
  Optical.Buffer.SamePhase.normalized (B' := X.comparedSlab) D.samePhase D.input.buffer.normalized

include D in
/-- The normals of the prefix are aligned at `1/2400`, and the seed has the bound `I₀`. -/
theorem aligned : X.comparedSlab.Aligned (1/2400) C.assembly.I₀ :=
  Optical.Buffer.SamePhase.aligned (B' := X.comparedSlab) D.samePhase D.input.buffer.aligned

include D in
/-- At every point one isometry `Q_{t,x}` satisfies
`|N_ω - Q_{t,x}ω| + ‖d_ωN - Q_{t,x}|_{T_ωS²}‖ ≤ 1/2400` for all angles and for both increasing
branches. -/
theorem isometry {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) : ∃ Q : Space →L[ℝ] Space,
    (∀ v w, X.datum.slab.slice (t,x) (Q v) (Q w) = ⟪v,w⟫) ∧ ∀ (σ : Sign) (θ : Sphere),
      X.datum.slab.length (t,x) (PhaseSlab.normal (increasing X.datum σ) (t,x) θ - Q θ) +
        mapNorm X.datum.slab (t,x) (angularD (PhaseSlab.normal (increasing X.datum σ) (t,x)) θ -
          Q.comp (planeAt θ).subtypeL) ≤ 1/2400 := by
  obtain ⟨Q,h₁,h₂⟩ := D.input.buffer.aligned.frame t ht x
  refine ⟨Q,fun v w => ?_,fun σ θ => ?_⟩
  · rw [← D.slab.slice (p := (t,x)) ht]
    exact h₁ v w
  · have h₃ : D.input.buffer.N (t,x) = PhaseSlab.normal (increasing X.datum σ) (t,x) :=
      funext fun θ => congrArg Prod.snd ((D.same σ).N (p := (t,x)) ht θ)
    rw [← h₃,← D.slab.length (p := (t,x)) ht,← D.slab.mapNorm (p := (t,x)) ht]
    exact h₂ θ

/-! ### The sign of the scalar -/

/-- The scalar `b⁻¹τ` of the angular estimates is `-c` for the scalar `c = □u` of the prefix. Hence
the norms agree, and the angular increments and the differential change their signs. -/
theorem amplitude {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    PhaseSlab.amplitude D.input.buffer.phase q θ = -X.wave q θ ∧
    |PhaseSlab.amplitude D.input.buffer.phase q θ| = |X.wave q θ| ∧
    (∀ ν, PhaseSlab.amplitude D.input.buffer.phase q θ -
      PhaseSlab.amplitude D.input.buffer.phase q ν = -(X.wave q θ - X.wave q ν)) ∧
    diff X.time (fun q => PhaseSlab.amplitude D.input.buffer.phase q θ) q = -X.dwave q θ := by
  have key (r : ℝ × Space) (hr : r.1 ∈ Icc 0 S) (θ : Sphere) :
      PhaseSlab.amplitude D.input.buffer.phase r θ = -X.wave r θ := by
    rw [D.samePhase.amplitude hr,X.wave_eq hr,neg_neg]
    rfl
  refine ⟨key q hq θ,by rw [key q hq θ,abs_neg],fun ν => ?_,?_⟩
  · rw [key q hq θ,key q hq ν]
    ring
  · rw [diff_same (J := X.time) (fun r hr => key r hr θ) hq]
    exact fderivWithin_fun_neg (Optical.Buffer.side_unique X.time _ ⟨hq,mem_univ _⟩)

/-! ### The shear split -/

/-- The field `X° = χ₀X + (1-χ₀)χ̂`. -/
def inner (q : ℝ × Space) (θ : Sphere) : (ℝ × Space) [×2]→L[ℝ] ℝ :=
  D.input.buffer.innerShear C.χ₀ D.U q θ

/-- The field `Y° = χ₀(χ̂ - X)`. -/
def rest (q : ℝ × Space) (θ : Sphere) : (ℝ × Space) [×2]→L[ℝ] ℝ :=
  D.input.buffer.restShear C.χ₀ D.U q θ

/-- The localized split `χ̂ = X° + Y°` of the shear of the prefix on the closed slab. -/
theorem split {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    D.inner q θ + D.rest q θ = two (chiHat X.phase q θ) := by
  rw [← D.samePhase.chiHat hq]
  exact D.input.buffer.innerShear_add_restShear C.χ₀ D.U q θ

/-- The bounds of `X°` and `Y°` for the norms of the prefix. The angles are arbitrary, and the
differences of the actual `Y°` are bounded in `L⁴(dV)` and `L⁶(dV)`. -/
theorem Estimates.split_bounds {D : SectorDatum C X h} (H : D.Estimates T) (α : Sphere) :
    ((⨆ q ∈ Icc 0 S ×ˢ (univ : Set Space), ⨆ σ, ‖PhaseSlab.size X.datum.slab q (D.inner q σ)‖ₑ) +
      X.opticalSlab.ownNorm 2 α (fun q => ‖PhaseSlab.size X.datum.slab q (D.inner q α)‖ₑ) +
        X.opticalSlab.ownNorm 6 α (fun q => ‖PhaseSlab.size X.datum.slab q (D.inner q α)‖ₑ) ≤
          ENNReal.ofReal (T.shear * η)) ∧
    X.opticalSlab.ownNorm 2 α (fun q => ‖PhaseSlab.size X.datum.slab q (D.rest q α)‖ₑ) ≤
      ENNReal.ofReal (T.shear * η) ∧
    X.opticalSlab.ownNorm 6 α (fun q => ‖PhaseSlab.size X.datum.slab q (D.rest q α)‖ₑ) ≤
      ENNReal.ofReal (T.shear * η) ∧
    eLpNorm (fun q => PhaseSlab.size X.datum.slab q (D.rest q α)) 6 X.dV ≤
      ENNReal.ofReal (T.shear * η) ∧
    ∀ r : ℝ≥0∞, r = 4 ∨ r = 6 → ∀ σ : Sphere,
      eLpNorm (fun q => PhaseSlab.size X.datum.slab q (D.rest q α - D.rest q σ)) r X.dV ≤
        ENNReal.ofReal (T.shear * η * ‖(α : Space) - σ‖) := by
  have hs (F : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ) (q : ℝ × Space) (hq : q.1 ∈ Icc 0 S) :
      PhaseSlab.size D.input.buffer.slab q (F q) = PhaseSlab.size X.datum.slab q (F q) :=
    D.slab.size hq (F q)
  have ho (r : ℝ≥0∞) (F : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ) :
      D.input.buffer.ownNorm r α (fun q => ‖PhaseSlab.size D.input.buffer.slab q (F q)‖ₑ) =
        X.opticalSlab.ownNorm r α fun q => ‖PhaseSlab.size X.datum.slab q (F q)‖ₑ :=
    D.samePhase.ownNorm (Q := D.input.buffer.toOpticalSlab) (Q' := X.opticalSlab) r α
      fun q hq => congrArg enorm (hs F q hq)
  have hv (r : ℝ≥0∞) (F : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ) :
      eLpNorm (fun q => PhaseSlab.size D.input.buffer.slab q (F q)) r
          (PhaseSlab.slabVolume D.input.buffer.slab) =
        eLpNorm (fun q => PhaseSlab.size X.datum.slab q (F q)) r X.dV := by
    rw [SignedPrefix.dV,← D.slab.slabVolume]
    exact eLpNorm_congr_ae ((PhaseSlab.slabVolume_carrier D.input.buffer.slab).mono
      fun q hq => hs F q hq)
  refine ⟨?_,?_,?_,?_,fun r hr σ => ?_⟩
  · refine le_trans (le_of_eq ?_) (H.shear.inner α)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (ho 2 fun q => D.inner q α).symm)
      (ho 6 fun q => D.inner q α).symm
    exact iSup_congr fun q => iSup_congr fun hq => iSup_congr fun σ =>
      congrArg enorm (hs (fun q => D.inner q σ) q hq.1).symm
  · exact (ho 2 fun q => D.rest q α).symm.trans_le (H.shear.rest_two α)
  · exact (ho 6 fun q => D.rest q α).symm.trans_le (H.shear.rest_six α)
  · exact (hv 6 fun q => D.rest q α).symm.trans_le (H.shear.rest_volume α)
  · exact (hv r fun q => D.rest q α - D.rest q σ).symm.trans_le (H.shear.rest_increment r hr α σ)

/-! ### Torsion and increments -/

/-- The cutoff torsion `‖χ₀(ζ_ω - ζ_ν)‖_{own,ω,2} ≤ C_half ηδ^{1/2}` for `ω ∈ B_ν` at every level,
with the measure `dt dA_t` of the target face and each torsion extended by zero on its own normal.
The constant `C_half ≥ 1` does not depend on the frequency. -/
theorem Estimates.torsion {D : SectorDatum C X h} (H : D.Estimates T) (j : ℕ) {ν θ : Sphere}
    (hθ : θ ∈ (X.system j).B ν) : 1 ≤ T.half ∧
    X.opticalSlab.ownNorm 2 θ (fun q => ‖PhaseSlab.size X.datum.slab q
      (one (C.χ₀ q.2 • ((X.phase.jet q θ).zeta - (X.phase.jet q ν).zeta)))‖ₑ) ≤
        ENNReal.ofReal (T.half * η * C.caps.δ j ^ (1/2 : ℝ)) := by
  obtain ⟨h₁,h₂,-⟩ := D.radius T j ν
  rw [← h₂] at hθ
  have h₃ := H.heat j ν θ hθ
  rw [h₁] at h₃
  refine ⟨T.one_le_half,(D.samePhase.ownNorm (Q := D.input.buffer.toOpticalSlab)
    (Q' := X.opticalSlab) 2 θ (F := fun q => ‖PhaseSlab.size D.input.buffer.slab q
      (one (C.assembly.ι q.2 • ((D.record T j).zeta q θ - (D.record T j).zeta q ν)))‖ₑ)
        fun q hq => ?_).symm.trans_le (iSup_le fun v => (eLpNorm_enorm _).trans_le (h₃ v))⟩
  rw [D.slab.size hq,C.cutoff_eq,← D.samePhase.jet hq θ,← D.samePhase.jet hq ν]
  rfl

/-- The increments of `τ`, `χ` and `d` on the whole target faces for every radius `0 < r ≤ c_F`, in
particular for `r = δ` at every frequency by `radius`. -/
theorem Estimates.increments {D : SectorDatum C X h} (H : D.Estimates T) {r : ℝ}
    (hr : r ∈ Ioc 0 (aperture C.assembly.toPreparation C.assembly.I₀)) {ν θ : Sphere}
    (hθ : ‖(θ : Space) - ν‖ ≤ r) :
    X.opticalSlab.ownNorm 2 θ (fun q => ‖X.tau q θ - X.tau q ν‖ₑ) +
        X.opticalSlab.secNorm 2 θ (fun q => ‖X.tau q θ - X.tau q ν‖ₑ) ≤
      ENNReal.ofReal (T.sym * η * r) ∧
    X.opticalSlab.ownNorm 2 θ (fun q => ‖PhaseSlab.size X.datum.slab q
        (two ((X.phase.jet q θ).chi - (X.phase.jet q ν).chi))‖ₑ) ≤
      ENNReal.ofReal (T.sym * η * r) ∧
    X.opticalSlab.ownNorm 2 θ (fun q => ‖(X.phase.jet q θ).d - (X.phase.jet q ν).d‖ₑ) +
        X.opticalSlab.secNorm 2 θ (fun q => ‖(X.phase.jet q θ).d - (X.phase.jet q ν).d‖ₑ) ≤
      ENNReal.ofReal (T.sym * η * r) := by
  have ho {F G : ℝ × Space → ℝ≥0∞} (hF : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → F q = G q) :
      D.input.buffer.ownNorm 2 θ F = X.opticalSlab.ownNorm 2 θ G :=
    D.samePhase.ownNorm (Q := D.input.buffer.toOpticalSlab) (Q' := X.opticalSlab) 2 θ hF
  have hs {F G : ℝ × Space → ℝ≥0∞} (hF : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → F q = G q) :
      D.input.buffer.secNorm 2 θ F = X.opticalSlab.secNorm 2 θ G :=
    D.samePhase.secNorm (Q := D.input.buffer.toOpticalSlab) (Q' := X.opticalSlab) 2 θ hF
  have h₁ (q : ℝ × Space) (hq : q.1 ∈ Icc 0 S) :
      ‖PhaseSlab.tau D.input.buffer.phase q θ - PhaseSlab.tau D.input.buffer.phase q ν‖ₑ =
        ‖X.tau q θ - X.tau q ν‖ₑ := by
    rw [D.samePhase.tau hq,D.samePhase.tau hq]
    rfl
  have h₂ (q : ℝ × Space) (hq : q.1 ∈ Icc 0 S) :
      ‖PhaseSlab.size D.input.buffer.slab q
          (two ((D.record T 0).chi q θ - (D.record T 0).chi q ν))‖ₑ =
        ‖PhaseSlab.size X.datum.slab q (two ((X.phase.jet q θ).chi - (X.phase.jet q ν).chi))‖ₑ := by
    rw [D.slab.size hq,← D.samePhase.jet hq θ,← D.samePhase.jet hq ν]
    rfl
  have h₃ (q : ℝ × Space) (hq : q.1 ∈ Icc 0 S) :
      ‖(D.record T 0).d q θ - (D.record T 0).d q ν‖ₑ =
        ‖(X.phase.jet q θ).d - (X.phase.jet q ν).d‖ₑ := by
    rw [← D.samePhase.jet hq θ,← D.samePhase.jet hq ν]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [← ho h₁,← hs h₁]
    exact (H.symbols 0).tau_increment ν r hr θ hθ
  · rw [← ho h₂]
    exact (H.symbols 0).chi_increment ν r hr θ hθ
  · rw [← ho h₃,← hs h₃]
    exact (H.symbols 0).d_increment_le ν r hr θ hθ

end Curvature.Aggregation.SectorDatum
