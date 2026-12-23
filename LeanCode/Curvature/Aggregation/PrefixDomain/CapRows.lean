import Curvature.Aggregation.PrefixDomain.CapGeometry

/-!
# The five items of the geometric record of a cap

Lemma `st:fd147-3:domain`. From the estimates of the prefix the norms `L²(dt)` of `τ,χ,d,ζ,k₁` on
the rays bound the mixed norms on the faces and at the centre. The first derivatives `Nτ`, `d_Pτ`,
`∇_Pχ`, `∇_Pζ`, `d_P(k(N,N))`, the ray derivative of `χ`, and `d_Pf_r`, `Nf_r` have their own bounds
on whole faces. Together with the increments on the cap and the split of the transport record they
give the record of `st:fm144-1:geometry-cap-input` for every constant `K₁ ≥ 2a` with `K₁ ≥ K_sh`.
-/

open MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (CapField ChartedSlab SlopeField)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (ordinaryLength ordinaryLength_nonneg)
open Optical.NormalData (Event)
open PrefixData (CapRecord)
open TransportCap (Plane)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {Z : SignedPrefix C S η}

namespace SignedPrefix.Supplied

variable {a : ℝ} (h : Z.Supplied a)
include h

theorem size_nonneg : 0 ≤ a * η := mul_nonneg (zero_le_one.trans h.one_le) Z.size.1.le

/-- The norm `L²(dt)` on a ray, also for the trace, which is bounded by its size. -/
theorem ray_le {F : CapField} (hF : F ∈ ({.tau,.chi,.d,.zeta,.k₁} : Set CapField)) (θ : Sphere)
    (z : ℝ × Plane) : eLpNorm (fun t => Z.charted.size F (t,(Z.charts.chart θ).x t z) θ) 2
      (volume.restrict (Icc 0 S)) ≤ ENNReal.ofReal (a * η) := by
  rcases hF with rfl | hF
  · have h₁ : ∀ᵐ t ∂volume.restrict (Icc 0 S),
        ‖Z.charted.size .tau (t,(Z.charts.chart θ).x t z) θ‖ ≤ a * η := by
      refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
      rw [Z.charted.size_tau (q := (t,(Z.charts.chart θ).x t z)) ht,Real.norm_eq_abs,abs_abs]
      exact h.trace (t,(Z.charts.chart θ).x t z) ht θ
    refine (eLpNorm_le_of_ae_bound h₁).trans ?_
    refine mul_le_of_le_one_left zero_le (ENNReal.rpow_le_one ?_ (by positivity))
    rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
    exact ENNReal.ofReal_le_one.mpr Z.datum.le_one
  · exact h.rays F hF θ z

/-- The mixed norms `L^∞_y L²_t` on every face and `L^∞_z L²_t` in all labels. -/
theorem mixed_le {F : CapField} (hF : F ∈ ({.tau,.chi,.d,.zeta,.k₁} : Set CapField)) (θ : Sphere) :
    (∀ v, (Z.charted.charts.chart θ).faceQ v (fun q => Z.charted.size F q θ) ≤
      ENNReal.ofReal (a * η)) ∧
    (Z.charted.charts.chart θ).Q (fun q => Z.charted.size F q θ) ≤ ENNReal.ofReal (a * η) := by
  have h₁ {Y : Type} [MeasurableSpace Y] {μ : Measure Y} (f : Y → ℝ≥0∞)
      (hf : ∀ y, f y ≤ ENNReal.ofReal (a * η)) : eLpNorm f ⊤ μ ≤ ENNReal.ofReal (a * η) := by
    rw [eLpNorm_exponent_top]
    exact essSup_le_of_ae_le _ (.of_forall fun y => (enorm_eq_self _).trans_le (hf y))
  exact ⟨fun v => h₁ _ fun y => h.ray_le hF θ (v,y),h₁ _ fun z => h.ray_le hF θ z⟩

/-- The own norm of the full gradient of `f_r` is at most `ae_r`, since `S ≤ 1`. -/
theorem gradient_face (r : ℕ) (θ : Sphere) (v : ℝ) :
    eLpNorm (Z.charted.gradient fun q => Z.f r q θ) 2 (Z.charted.face v θ) ≤
      ENNReal.ofReal (a * Z.e r) := by
  have h₁ : ContinuousOn (Z.opticalSlab.gradLength fun q => Z.f r q θ) (Icc 0 S ×ˢ univ) :=
    Z.gradLength_continuous (Buffer.function_contDiff (Z.symbol_smooth r θ))
  exact Z.charted.face_of_sections (F := Z.charted.gradient fun q => Z.f r q θ) h₁ θ
    (fun t ht v => h.gradient r θ v t ht) v

/-- `‖d_Pf_r‖ + ‖Nf_r‖` in `L²` on every face, each at most `ae_r`. -/
theorem symbol_face (r : ℕ) (θ : Sphere) (v : ℝ) :
    eLpNorm (fun q => Z.charted.gradP θ (fun q => Z.f r q θ) q) 2 (Z.charted.face v θ) ≤
      ENNReal.ofReal (a * Z.e r) ∧
    eLpNorm (fun q => Z.charted.normalD θ (fun q => Z.f r q θ) q) 2 (Z.charted.face v θ) ≤
      ENNReal.ofReal (a * Z.e r) := by
  have h₁ (q : Event) (hq : q.1 ∈ Icc 0 S) := Z.charted.slope_le hq θ (Z.symbol_smooth r θ)
  exact ⟨(Z.charted.face_mono θ (fun q hq => (h₁ q hq).1) v 2).trans (h.gradient_face r θ v),
    (Z.charted.face_mono θ (fun q hq => (h₁ q hq).2) v 2).trans (h.gradient_face r θ v)⟩

/-- `‖d_Pf_r‖_{L²_yL^∞_t} ≤ ae_r` on every face. -/
theorem symbol_ray (r : ℕ) (θ : Sphere) (v : ℝ) : (Z.charted.charts.chart θ).faceR v
    (fun q => Z.charted.gradP θ (fun q => Z.f r q θ) q) ≤ ENNReal.ofReal (a * Z.e r) := by
  refine le_trans (le_of_eq ?_) (le_add_self.trans (h.cut.value r v θ))
  refine TransportCap.mixed_congr measurableSet_Icc fun t ht y => ?_
  exact congrArg (‖·‖ₑ) (Z.charted.size_gradP (q := (t,(Z.charts.chart θ).x t (v,y))) ht θ _).symm

/-- The first derivatives of the geometric fields on every face. -/
theorem slope_face (F : SlopeField) (θ : Sphere) (v : ℝ) :
    eLpNorm (fun q => Z.charted.slope F q θ) 2 (Z.charted.face v θ) ≤ ENNReal.ofReal (a * η) := by
  have ht : SmoothFunction (Time.Domain.closedInterval Z.datum.pos) Space fun q => Z.tau q θ :=
    PhaseSlab.joint_slab (PhaseSlab.joint_tau Z.phase) (mem_univ θ)
  have h₁ : eLpNorm (Z.charted.gradient fun q => Z.tau q θ) 2 (Z.charted.face v θ) ≤
      ENNReal.ofReal (a * η) := (le_self_add.trans le_self_add).trans (h.cut.first v θ)
  have h₂ (q : Event) (hq : q.1 ∈ Icc 0 S) := Z.charted.slope_le hq θ ht
  cases F with
  | Ntau =>
    refine (Z.charted.face_mono θ (fun q hq => ?_) v 2).trans h₁
    change ‖|Z.charted.normalD θ (fun q => Z.tau q θ) q|‖ ≤ _
    rw [Real.norm_eq_abs,abs_abs]
    exact (h₂ q hq).2
  | dPtau => exact (Z.charted.face_mono θ (fun q hq => (h₂ q hq).1) v 2).trans h₁
  | nablaChi =>
    exact (((le_add_self.trans le_self_add).trans le_self_add).trans (h.face.first .chi v θ))
  | nablaZeta =>
    exact (((le_add_self.trans le_self_add).trans le_self_add).trans (h.face.first .zeta v θ))
  | dPk =>
    refine le_trans (Z.charted.face_mono θ (fun q hq => ?_) v 2)
      ((le_add_self.trans le_self_add).trans (h.cut.first v θ))
    exact (congrArg (‖·‖) (Z.charted.size_gradP hq θ _)).ge

/-- The derivative of `χ` along `nL`, by `0 < n ≤ 1`. -/
theorem rate_face (θ : Sphere) (v : ℝ) :
    eLpNorm (fun q => Z.charted.rayChi q θ) 2 (Z.charted.face v θ) ≤ ENNReal.ofReal (a * η) := by
  have h₁ : eLpNorm (ordinaryLength Z.phase θ .Lchi) 2 (Z.charted.face v θ) ≤
      ENNReal.ofReal (a * η) := (le_add_self.trans le_self_add).trans (h.face.first .chi v θ)
  refine (Z.charted.face_mono θ (fun q hq => ?_) v 2).trans h₁
  have h₂ := Z.charted.n_mem q hq
  have h₃ := ordinaryLength_nonneg Z.phase θ .Lchi q
  have h₄ : Z.charted.rayChi q θ = Z.charted.slab.n q * ordinaryLength Z.phase θ .Lchi q :=
    Z.charted.ordinary_ray hq θ
  rw [h₄,Real.norm_of_nonneg h₃,Real.norm_of_nonneg (mul_nonneg (by linarith [h₂.1]) h₃)]
  exact mul_le_of_le_one_left h₃ h₂.2

/-- The initial trace of `χ` in `L⁴(dA₀)`. -/
theorem initial_le (θ : Sphere) (v : ℝ) :
    eLpNorm (fun x => Z.charted.size .chi (0,x) θ) 4 (Z.charted.area 0 v θ) ≤
      ENNReal.ofReal (a * η) := by
  refine le_trans (le_of_eq ?_) (le_add_self.trans (h.cut.first v θ))
  refine congrArg (fun f => eLpNorm f 4 (Z.area 0 v θ)) (funext fun x => ?_)
  exact (Z.charted.ordinary_chi (q := (0,x)) ⟨le_rfl,Z.datum.pos.le⟩ θ).symm

/-- The bulk norm of `k` and the supremum of `|∇ log n|`, from the lapse row. -/
theorem bulk_le : eLpNorm (fun q => Canonical.len Z.charted.slab q (two (Z.charted.slab.k q))) 6
      Z.charted.dV + (⨆ q ∈ {q : Event | q.1 ∈ Icc 0 S}, ‖Z.charted.lapseSlope q‖ₑ) ≤
    ENNReal.ofReal (a * η) := by
  have h₁ : eLpNorm (fun q => Canonical.len Z.charted.slab q (two (Z.charted.slab.k q))) 6
      Z.charted.dV = eLpNorm (PrefixData.secondLength Z.datum.slab) 6 Z.dV := by
    obtain ⟨θ⟩ : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    exact eLpNorm_congr_ae (Z.charted.dV_mem.mono fun q hq => (Z.charted.ordinary_k hq θ).symm)
  have h₂ : (⨆ q ∈ {q : Event | q.1 ∈ Icc 0 S}, ‖Z.charted.lapseSlope q‖ₑ) ≤
      ⨆ q ∈ Icc 0 S ×ˢ (univ : Set Space), ‖PrefixData.gradientLength Z.datum.slab
        (fun q => Real.log (Z.datum.slab.n q)) q‖ₑ :=
    iSup₂_le fun q hq => le_iSup₂ (f := fun q (_ : q ∈ Icc 0 S ×ˢ (univ : Set Space)) =>
      ‖PrefixData.gradientLength Z.datum.slab (fun q => Real.log (Z.datum.slab.n q)) q‖ₑ) q
        ⟨hq,mem_univ _⟩
  rw [h₁]
  exact (add_le_add le_add_self h₂).trans h.slopes

end SignedPrefix.Supplied

namespace CapChoice

variable {K Ksh lo hi : ℝ} {s : CapChoice Z} {I : Z.LabelInterval lo hi} {h₁ : 1 ≤ Ksh}
    {hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh} {hK : Z.ComparedAt K} {h₀ : 1 ≤ K} {hc : s.Chord K}
    {Xo Yo : Event → Sphere → Tensor Space 0 2} {Ca A₀ C₀ a : ℝ}
    (H : CapRecord (s.transportCap hK hc) (Z.localizerAt h₁ hχ) Xo Yo Ca A₀ C₀)
    (hZ : Z.Supplied a)
include H hZ

/-- The five items of `st:fm144-1:geometry-cap-input` with the constant `K₁`. -/
theorem geometry_bounds {K₁ : ℝ} (hi : s.Increments a) (ha : 2 * a ≤ K₁) (hs : Ksh ≤ K₁) :
    (s.chordCap h₀ hc).GeometryBounds (I.symbol s.r) K₁ Xo Yo := by
  have hη : 0 ≤ η := Z.size.1.le
  have he : 0 ≤ Z.e s.r := (Z.e_pos s.r).le
  have ha₀ : 0 ≤ a := zero_le_one.trans hZ.one_le
  have hδ : 0 ≤ C.caps.δ s.j := (C.caps.δ_mem s.j).1.le
  have e₁ : (s.chordCap h₀ hc).cap = (Z.system s.j).B s.ν := s.weighted_spec.1
  have e₂ : (s.chordCap h₀ hc).datum.δ = C.caps.δ s.j := s.weighted_spec.2.1
  have h₂ : a ≤ K₁ := by linarith
  have h₃ : ENNReal.ofReal (a * η) ≤ ENNReal.ofReal (K₁ * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₂ hη)
  have h₄ : ENNReal.ofReal (a * Z.e s.r) ≤ ENNReal.ofReal (K₁ * Z.e s.r) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₂ he)
  have hf {F : CapField} (hF : F ∈ ({.tau,.chi,.d} : Set CapField)) :
      F ∈ ({.tau,.chi,.d,.zeta,.k₁} : Set CapField) := by
    rcases hF with rfl | rfl | rfl <;> simp
  have hS := H.physical.split
  exact {
    face := fun F hF θ _ v => ((hZ.mixed_le (hf hF) θ).1 v).trans h₃
    centre := fun F hF => (hZ.mixed_le (hf hF) _).2.trans h₃
    increment := fun F hF => by
      rw [e₁,e₂]
      refine (hi.fields F hF).trans (ENNReal.ofReal_le_ofReal ?_)
      change a * η * C.caps.δ s.j ≤ K₁ * η * C.caps.δ s.j
      gcongr
    trace := fun q hq θ _ => (hZ.trace q hq θ).trans (mul_le_mul_of_nonneg_right h₂ hη)
    borel_X := hS.borel_X
    borel_Y := hS.borel_Y
    sum := hS.sum
    small := fun q hq θ hθ => (hS.small q hq θ hθ).trans (mul_le_mul_of_nonneg_right hs hη)
    split := fun θ hθ => by
      refine (hS.increment θ hθ 4 (.inl rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
      change Ksh * η * (s.chordCap h₀ hc).datum.δ ≤ K₁ * η * (s.chordCap h₀ hc).datum.δ
      rw [e₂]
      gcongr
    torsion := by
      rw [e₁,e₂]
      refine hi.torsion.trans (ENNReal.ofReal_le_ofReal ?_)
      change a * η * √(C.caps.δ s.j) ≤ K₁ * η * √(C.caps.δ s.j)
      gcongr
    torsion_centre := by
      refine (add_le_add (hZ.mixed_le (F := .zeta) (by simp) _).2
        (hZ.mixed_le (F := .k₁) (by simp) _).2).trans ?_
      rw [← ENNReal.ofReal_add hZ.size_nonneg hZ.size_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      calc a * η + a * η = 2 * a * η := by ring
        _ ≤ K₁ * η := mul_le_mul_of_nonneg_right ha hη
    own := fun F _ d hd => (iSup₂_le fun θ _ => le_iSup₂_of_le (f := fun θ (_ : θ ∈ univ) =>
      ⨆ v, eLpNorm (fun q => Z.charted.size F q θ) d (Z.charted.face v θ)) θ (mem_univ θ)
        le_rfl).trans ((hZ.own F d hd).trans h₃)
    bulk := hZ.bulk_le.trans h₃
    initial := fun θ _ v => (hZ.initial_le θ v).trans h₃
    ray := iSup₂_le fun θ _ => iSup_le fun v => (hZ.rate_face θ v).trans h₃
    slope := fun F => iSup₂_le fun θ _ => iSup_le fun v => (hZ.slope_face F θ v).trans h₃
    symbol_ray := fun θ _ v => (hZ.symbol_ray s.r θ v).trans h₄
    symbol_section := iSup₂_le fun θ _ => iSup_le fun v => (hZ.symbol_face s.r θ v).1.trans h₄
    symbol_normal := iSup₂_le fun θ _ => iSup_le fun v => (hZ.symbol_face s.r θ v).2.trans h₄ }

end CapChoice
end Curvature.Aggregation
