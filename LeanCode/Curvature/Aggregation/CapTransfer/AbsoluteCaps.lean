import Curvature.Aggregation.CapTransfer.SliceCap
import Curvature.Aggregation.CapTransfer.SliceSymbols

/-!
# The bound of the caps on a slice

Lemma `st:fd137-2:absolute-caps`. If the symbol `Y` has norm at most `M` in `L²(dA_t)` on every
section at the time `t` and for all angles of the cap, the cap `A_σ^k[Y;v₁]` has norm at most
`2π c_* (K c_*)^k M γ_σ √Λ` in `L²(dμ_t)`, which is at most `2π D_k M γ_σ √Λ`. Only the values of
`Y` at the time `t` and on the cap are used. They have to be Borel and bounded in the angle, which
holds for tensor symbols which are continuous on the product of the slice and the cap. The symbols
`Nf` and `(d_P f)^♯` are included if the full spatial gradient `∇f` has the bound `M`.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff ENNReal Manifold Real Topology
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere σ)
open CapInputs
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TensorCoarea (LevelSlab moment norm_of_squares ofPhase ofPhase_b ofPhase_sectionNorm)
open TransportCap (SliceFrame rank)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {h : AnnularDatum} {K : ℝ} (c : ChordCap G h K)

/-- The area `πδ²` of the cap with the factor `2π b₊`, `b₊ = 2`, has the root `2πδ`. -/
theorem area_root : (σ c.cap * ENNReal.ofReal (2*π) * ENNReal.ofReal 2) ^ (1/2:ℝ) =
    ENNReal.ofReal (2*π*c.datum.δ) := by
  have h₁ : σ c.cap = ENNReal.ofReal (π * c.datum.δ ^ 2) := c.datum.cap_area
  have hδ := c.datum.δ_pos
  rw [h₁,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    show π * c.datum.δ ^ 2 * (2*π) * 2 = (2*π*c.datum.δ) ^ 2 by ring,← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by positivity)]

/-- `Λ δ = c_* √Λ`. -/
theorem scale_radius : h.Λ * c.datum.δ = h.c * √h.Λ := by
  have hΛ : 0 < h.Λ := ScalarPair.Λ_pos h
  have h₁ : c.datum.δ = h.c / √h.Λ := rfl
  have h₂ : √h.Λ ≠ 0 := (Real.sqrt_pos.mpr hΛ).ne'
  rw [h₁,mul_div_assoc',div_eq_iff h₂,mul_assoc,Real.mul_self_sqrt hΛ.le,mul_comm]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace W] [BorelSpace W] {Y : Event → Sphere → W} {t : ℝ}

/-- Lemma `st:fd137-2:absolute-caps` on one cap with the chord constant `K`. -/
theorem slice_cap (e : SliceFrame G.slab) (k : ℕ) (ht : t ∈ Icc 0 S)
    (hY : Measurable (((univ : Set Space) ×ˢ c.cap).restrict fun p => Y (t,p.1) p.2))
    (hb : ∀ x, ∃ C, ∀ θ ∈ c.cap, ‖Y (t,x) θ‖ ≤ C) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ z, ∀ θ ∈ c.cap,
      eLpNorm (fun x => Y (t,x) θ) 2 (G.area t z θ) ≤ ENNReal.ofReal M) :
    eLpNorm (fun x => c.signed e (-1) k Y (t,x)) 2 (PhaseSlab.sliceVolume G.slab t) ≤
      ENNReal.ofReal (2*π*h.c*(K*h.c)^k*M*c.γ*√h.Λ) := by
  have hK : 0 ≤ (K * h.c) ^ k :=
    pow_nonneg (mul_nonneg (zero_le_one.trans c.one_le) h.c_pos.le) k
  have hγ : 0 ≤ c.γ := c.datum.γ_nonneg
  have hδ := c.datum.δ_pos
  have h₁ := (ofPhase G.phase).fixed_coarea c.cap_measurable (capDatum_moment c)
    (amplitude_section (c := c) (e := e) (k := k) hY hb) (β := 2)
    (fun s hs x => ⟨one_half_pos.trans_le (G.n_mem (s,x) hs).1,(G.n_mem (s,x) hs).2⟩)
    fun s hs x θ => (ofPhase_b G.phase hs x).trans_le
      ((G.b_mem (q := (s,x)) hs θ).2.trans (by norm_num))
  have h₂ := h₁.2.2.2.2.2.1 t ht
  have h₃ := norm_of_squares h₂.1 h₂.2
  have h₄ : (ofPhase G.phase).sectionNorm c.cap
      (fun p θ => ‖sliceAmplitude c e k Y t p θ‖ₑ) t ≤ ENNReal.ofReal ((K * h.c) ^ k * M) := by
    rw [ofPhase_sectionNorm]
    refine iSup_le fun z => iSup₂_le fun θ hθ => ?_
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x => sliceAmplitude c e k Y t (t,x) θ)
      (g := fun x => Y (t,x) θ) (c := (K * h.c) ^ k)
      (.of_forall fun x => amplitude_length (q := (t,x)) ht hθ) 2).trans ?_
    rw [ENNReal.ofReal_mul hK]
    exact mul_le_mul' le_rfl (hs z θ hθ)
  have h₅ : (fun x => c.signed e (-1) k Y (t,x)) = fun x =>
      Spectral.synthesis ((ofPhase G.phase).phase (t,x)) (sliceAmplitude c e k Y t (t,x))
        (capDatum c) := funext fun x => slice_synthesis ht hY hb x
  rw [h₅]
  refine h₃.trans ?_
  rw [area_root]
  refine (mul_le_mul' (mul_le_mul' le_rfl h₄) (capDatum_square c)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine congrArg ENNReal.ofReal ?_
  calc _ = 2*π*(h.Λ*c.datum.δ)*(K*h.c)^k*M*c.γ := by ring
    _ = _ := by rw [scale_radius]; ring

/-! ### The geometry pair -/

variable {κ : GeometryConstants} (P : GeometryPair κ G) (m : Fin 2)

/-- The bound `2π c_* (K c_*)^k M γ_σ √Λ`, with the chord constant `K` of the geometry datum. -/
def sliceBound (k : ℕ) (M : ℝ) : ℝ :=
  2*π*P.spectral.c*(κ.K*P.spectral.c)^k*M*P.γ m*√P.spectral.Λ

/-- `c_* (K c_*)^k ≤ D_k`, so that the bound is at most `2π D_k M γ_σ √Λ`. -/
theorem sliceBound_le (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    sliceBound P m k M ≤ 2*π*P.D k*M*P.γ m*√P.spectral.Λ := by
  have hc := P.spectral.c_pos
  have hK : 0 ≤ κ.K := zero_le_one.trans κ.one_le_K
  have hγ : 0 ≤ P.γ m := (P.cap m).datum.γ_nonneg
  have h₁ : P.spectral.c * (κ.K*P.spectral.c)^k ≤ P.D k := by
    have h₂ : (κ.K*P.spectral.c)^k ≤ (κ.A*P.spectral.c)^k :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right κ.K_le_A hc.le) k
    have h₃ : 0 ≤ (κ.A*P.spectral.c)^k := (by positivity : 0 ≤ (κ.K*P.spectral.c)^k).trans h₂
    have h₄ : (1:ℝ) ≤ (1+k)^4 := one_le_pow₀ (by linarith [k.cast_nonneg (α := ℝ)])
    calc _ ≤ 1 * (κ.A*P.spectral.c)^k :=
          mul_le_mul P.spectral.c_le h₂ (by positivity) zero_le_one
      _ ≤ κ.C * (κ.A*P.spectral.c)^k := mul_le_mul_of_nonneg_right κ.one_le_C h₃
      _ ≤ κ.C * (κ.A*P.spectral.c)^k * (1+k)^4 :=
          le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans κ.one_le_C) h₃) h₄
  calc sliceBound P m k M =
      2*π*(P.spectral.c*(κ.K*P.spectral.c)^k)*(M*P.γ m*√P.spectral.Λ) := by rw [sliceBound]; ring
    _ ≤ 2*π*P.D k*(M*P.γ m*√P.spectral.Λ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)
    _ = _ := by ring

variable (e : SliceFrame G.slab) (k : ℕ) (ht : t ∈ Icc 0 S) {M : ℝ} (hM : 0 ≤ M)
include ht hM

/-- The bound for symbols which on the slice are Borel, and at every point bounded in the angle. -/
theorem absolute_borel
    (hY : Measurable (((univ : Set Space) ×ˢ P.B m).restrict fun p => Y (t,p.1) p.2))
    (hb : ∀ x, ∃ C, ∀ θ ∈ P.B m, ‖Y (t,x) θ‖ ≤ C)
    (hs : ∀ z, ∀ θ ∈ P.B m,
      eLpNorm (fun x => Y (t,x) θ) 2 (G.area t z θ) ≤ ENNReal.ofReal M) :
    eLpNorm (fun x => P.A m e 1 k Y (t,x)) 2 (PhaseSlab.sliceVolume G.slab t) ≤
      ENNReal.ofReal (sliceBound P m k M) := by
  have hc := P.spectral.c_pos
  have hγ : 0 ≤ P.γ m := (P.cap m).datum.γ_nonneg
  have hK : 0 ≤ κ.single.K := zero_le_one.trans κ.single.one_le_K
  refine (slice_cap (P.cap m).toChordCap e k ht hY hb hM hs).trans (ENNReal.ofReal_le_ofReal ?_)
  have h₁ : (κ.single.K*P.spectral.c)^k ≤ (κ.K*P.spectral.c)^k :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right κ.single_le hc.le) k
  change 2*π*P.spectral.c*(κ.single.K*P.spectral.c)^k*M*P.γ m*√P.spectral.Λ ≤ sliceBound P m k M
  rw [sliceBound]
  gcongr

/-- **Lemma** `st:fd137-2:absolute-caps`. For a spatial tensor symbol whose values on constant
vectors are continuous on the product of the slice at the time `t` and the cap, both estimates hold
for every rank `k`, also on the end slices. -/
theorem absolute_caps {r : ℕ} {T : Event → Sphere → Space [×r]→L[ℝ] ℂ} (hT : ∀ v : Fin r → Space,
      ContinuousOn (fun p : Space × Sphere => T (t,p.1) p.2 v) (univ ×ˢ P.B m))
    (hs : ∀ z, ∀ θ ∈ P.B m, eLpNorm (fun x => Canonical.len G.slab (t,x) (T (t,x) θ)) 2
      (G.area t z θ) ≤ ENNReal.ofReal M) :
    eLpNorm (fun x => P.A m e 1 k (fun q θ => components e q (T q θ)) (t,x)) 2
        (PhaseSlab.sliceVolume G.slab t) ≤ ENNReal.ofReal (sliceBound P m k M) ∧
      sliceBound P m k M ≤ 2*π*P.D k*M*P.γ m*√P.spectral.Λ := by
  have h₁ := components_slice (e := e) ht (isCompact_closedBall _ _ : IsCompact (P.B m)) hT
  refine ⟨absolute_borel P m e k ht hM h₁.1 h₁.2 fun z θ hθ => ?_,sliceBound_le P m k hM⟩
  refine (eLpNorm_congr_norm_ae (.of_forall fun x => ?_)).trans_le (hs z θ hθ)
  rw [components_norm (q := (t,x)) ht,Real.norm_of_nonneg (Canonical.len_nonneg _)]

/-- The version for a spatial vector field `X = a^♯`. -/
theorem absolute_vector {X : Event → Sphere → Space} {a : Event → Sphere → Space →L[ℝ] ℝ}
    (hX : ∀ x θ, X (t,x) θ = Canonical.raise G.slab (t,x) (a (t,x) θ))
    (ha : ∀ v, ContinuousOn (fun p : Space × Sphere => a (t,p.1) p.2 v) (univ ×ˢ P.B m))
    (hs : ∀ z, ∀ θ ∈ P.B m, eLpNorm (fun x => G.slab.length (t,x) (X (t,x) θ)) 2 (G.area t z θ) ≤
      ENNReal.ofReal M) :
    eLpNorm (fun x => P.A m e 1 k (fun q θ => vectorArray e q (X q θ)) (t,x)) 2
      (PhaseSlab.sliceVolume G.slab t) ≤ ENNReal.ofReal (sliceBound P m k M) := by
  have h₁ (x : Space) (θ : Sphere) : vectorArray e (t,x) (X (t,x) θ) =
      components e (t,x) (complexify (one (a (t,x) θ))) := by
    rw [hX,components_raise (q := (t,x)) ht]
  have h₂ := components_slice (e := e) ht (isCompact_closedBall _ _ : IsCompact (P.B m))
    (T := fun q θ => complexify (one (a q θ)))
      fun v => Complex.continuous_ofReal.comp_continuousOn (ha (v 0))
  refine absolute_borel P m e k ht hM ((congrArg Measurable (funext fun p => ?_)).mpr h₂.1)
    (fun x => (h₂.2 x).imp fun C hC θ hθ => ?_) fun z θ hθ => ?_
  · exact h₁ p.1.1 p.1.2
  · rw [h₁]
    exact hC θ hθ
  · refine (eLpNorm_congr_norm_ae (.of_forall fun x => ?_)).trans_le (hs z θ hθ)
    rw [vectorArray_norm (q := (t,x)) ht]
    exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).symm

section Gradient

variable {f : Event → Sphere → ℝ} (hf : G.phase.JointFunction f)
    (hs : ∀ z, ∀ θ ∈ P.B m, eLpNorm (fun x => G.gradient (fun q => f q θ) (t,x)) 2
      (G.area t z θ) ≤ ENNReal.ofReal M)
include hf hs

theorem normal_caps : eLpNorm (fun x => P.A m e 1 k
    (fun q θ => (G.normalD θ (fun q => f q θ) q : ℂ)) (t,x)) 2 (PhaseSlab.sliceVolume G.slab t) ≤
      ENNReal.ofReal (sliceBound P m k M) := by
  have hc : Continuous fun p : Space × Sphere =>
      (G.normalD p.2 (fun q => f q p.2) (t,p.1) : ℂ) :=
    Complex.continuous_ofReal.comp (normal_continuous hf ht)
  refine absolute_borel P m e k ht hM
    (Y := fun q θ => (G.normalD θ (fun q => f q θ) q : ℂ)) ?_ (fun x => ?_) fun z θ hθ => ?_
  · exact hc.measurable.comp measurable_subtype_coe
  · have h₁ : Continuous fun θ : Sphere => (G.normalD θ (fun q => f q θ) (t,x) : ℂ) :=
      hc.comp (continuous_const.prodMk continuous_id)
    exact (isCompact_closedBall _ _ : IsCompact (P.B m)).exists_bound_of_continuousOn
      h₁.continuousOn
  · refine (eLpNorm_mono_real fun x => ?_).trans (hs z θ hθ)
    rw [Complex.norm_real]
    exact normal_le (q := (t,x)) ht θ (PhaseSlab.joint_slab hf (mem_univ θ))

theorem section_caps : eLpNorm (fun x => P.A m e 1 k (fun q θ => vectorArray e q
    (Canonical.raise G.slab q (Canonical.screenD G.phase q θ fun q => f q θ))) (t,x)) 2
      (PhaseSlab.sliceVolume G.slab t) ≤ ENNReal.ofReal (sliceBound P m k M) := by
  refine absolute_vector P m e k ht hM (a := fun q θ => Canonical.screenD G.phase q θ
    fun q => f q θ) (fun _ _ => rfl) (fun v => (section_continuous hf ht v).continuousOn)
      fun z θ hθ => (eLpNorm_mono_real fun x => ?_).trans (hs z θ hθ)
  refine (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le ?_
  exact (Canonical.raise_length (D := G.slab) (p := (t,x)) ht _).trans_le
    (section_le (q := (t,x)) ht θ (PhaseSlab.joint_slab hf (mem_univ θ)))

theorem full_caps : eLpNorm (fun x => P.A m e 1 k
    (fun q θ => vectorArray e q (G.slab.grad q fun q => f q θ)) (t,x)) 2
      (PhaseSlab.sliceVolume G.slab t) ≤ ENNReal.ofReal (sliceBound P m k M) :=
  absolute_vector P m e k ht hM (a := fun q θ =>
    (NormalSlab.diff (Time.Domain.closedInterval G.pos) (fun q => f q θ) q).comp (.inr ℝ ℝ Space))
      (fun x θ => PositivePhase.grad_diff (p := (t,x)) (PhaseSlab.joint_slab hf (mem_univ θ)) ht)
        (fun v => (spatial_continuous hf ht v).continuousOn) hs

/-- **Lemma** `st:fd137-2:absolute-caps`, the symbols `Nf`, `(d_P f)^♯` and `∇f` of a jointly smooth
function `f` whose full spatial gradient has norm at most `M` on the sections. -/
theorem gradient_caps :
    let μ := PhaseSlab.sliceVolume G.slab t
    let C := sliceBound P m k M
    eLpNorm (fun x => P.A m e 1 k (fun q θ => (G.normalD θ (fun q => f q θ) q : ℂ)) (t,x)) 2 μ ≤
        ENNReal.ofReal C ∧
      eLpNorm (fun x => P.A m e 1 k (fun q θ => vectorArray e q (Canonical.raise G.slab q
        (Canonical.screenD G.phase q θ fun q => f q θ))) (t,x)) 2 μ ≤ ENNReal.ofReal C ∧
      eLpNorm (fun x => P.A m e 1 k (fun q θ => vectorArray e q (G.slab.grad q fun q => f q θ))
        (t,x)) 2 μ ≤ ENNReal.ofReal C ∧
      C ≤ 2*π*P.D k*M*P.γ m*√P.spectral.Λ :=
  ⟨normal_caps P m e k ht hM hf hs,section_caps P m e k ht hM hf hs,
    full_caps P m e k ht hM hf hs,sliceBound_le P m k hM⟩

end Gradient

omit hM in
/-- The symbols `Nf`, `(d_P f)^♯` and `∇f` for the normal data, where `M = K_b e` for the symbol `f`
of the pair on every slice. -/
theorem record_caps {κ : NormalConstants} (P : NormalPair κ G) :
    let μ := PhaseSlab.sliceVolume G.slab t
    let C := sliceBound P.toGeometryPair m k (κ.Kb*P.symbol.e)
    let f := P.symbol.f
    eLpNorm (fun x => P.A m e 1 k (fun q θ => (G.normalD θ (fun q => f q θ) q : ℂ)) (t,x)) 2 μ ≤
        ENNReal.ofReal C ∧
      eLpNorm (fun x => P.A m e 1 k (fun q θ => vectorArray e q (Canonical.raise G.slab q
        (Canonical.screenD G.phase q θ fun q => f q θ))) (t,x)) 2 μ ≤ ENNReal.ofReal C ∧
      eLpNorm (fun x => P.A m e 1 k (fun q θ => vectorArray e q (G.slab.grad q fun q => f q θ))
        (t,x)) 2 μ ≤ ENNReal.ofReal C ∧
      C ≤ 2*π*P.D k*(κ.Kb*P.symbol.e)*P.γ m*√P.spectral.Λ :=
  gradient_caps P.toGeometryPair m e k ht
    (mul_nonneg (zero_le_one.trans κ.one_le_Kb) P.symbol.e_pos.le) P.symbol.f_joint
      ((P.normal m).gradient_section t ht)

end Curvature.Aggregation.CapTransfer
