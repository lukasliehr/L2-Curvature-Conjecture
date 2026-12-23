import Curvature.Optical.AngularGeometry.MixedProduct
import Curvature.Optical.Buffer.Angular.OrdinaryFrame
import Curvature.Optical.MassiveShear.AngularGradient.Envelope

/-!
# The comparison function over the face

For `st:fd116-2:angular-gradient`. The comparison function is small in `L²` over the whole face,
with a constant which depends on `K` alone. The curvature components and the incoming derivative of
the shear are bounded there by the hypotheses. In `|D_ωχ||κ|` the first factor lies in
`L²_y L^∞_t`. The second one lies in `L^∞_y L²_t`, since `κ = κ̄ + d_P log n`, the lapse gradient is
small almost everywhere and the time interval has length at most one.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space planeAt)
open PhaseSlab (chiHat)
open Sharp (X slab)

section Lapse

variable {S : ℝ} (G : Geometry S) (θ : Sphere)

/-- `κ̄` is a smooth screen field. -/
private theorem barred_tensor :
    G.phase.ScreenTensor θ fun p => AngularGeometry.one (G.phase.jet p θ).U := by
  have h : G.phase.ScreenField fun p θ => AngularGeometry.one (G.phase.jet p θ).U :=
    { smooth := .of fun _ hψ => ⟨_,fun _ hθ => comp_U hψ hθ⟩
      screen := fun _ hp _ hθ =>
        ContinuousMultilinearMap.ext fun m => (G.phase.laws hp hθ).U_proj (m 0) }
  exact screen_tensor h (mem_univ θ)

variable {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
include hp

/-- `|∇ log n| = n⁻¹|∇n|`. -/
private theorem log_length : G.slab.length p (G.slab.grad p G.phase.logn) =
    (G.slab.n p)⁻¹ * G.slab.length p (G.slab.grad p G.slab.n) := by
  have hn : 0 < G.slab.n p := G.slab.positive p.1 hp p.2
  have hd : DifferentiableAt ℝ (fun x => G.slab.n (p.1,x)) p.2 :=
    (PositivePhase.slice_smooth G.slab.smooth_lapse hp).contDiff.differentiable (by simp) p.2
  have hl : fderiv ℝ (fun x => G.phase.logn (p.1,x)) p.2 =
      (G.slab.n p)⁻¹ • fderiv ℝ (fun x => G.slab.n (p.1,x)) p.2 := fderiv.log hd hn.ne'
  have he : G.slab.grad p G.phase.logn = (G.slab.n p)⁻¹ • G.slab.grad p G.slab.n := by
    rw [PhaseSlab.grad_eq,PhaseSlab.grad_eq,hl,map_smul]
  rw [he,PhaseSlab.length_smul,abs_of_pos (inv_pos.mpr hn)]

/-- `|κ| ≤ |κ̄| + n⁻¹|∇n|`. -/
private theorem kappa_split : G.mag θ (fun p => AngularGeometry.one (G.phase.jet p θ).kappa) p ≤
    G.mag θ (fun p => AngularGeometry.one (G.phase.jet p θ).U) p +
      (G.slab.n p)⁻¹ * G.slab.length p (G.slab.grad p G.slab.n) := by
  obtain ⟨b,hb⟩ := Buffer.exists_adapted hp G.phase θ
  have h := hb.gradient_sq hp G.phase.smooth_logn
  have hv : G.phase.size p θ (AngularGeometry.one (G.phase.gradP θ G.phase.logn p)) ≤
      (G.slab.n p)⁻¹ * G.slab.length p (G.slab.grad p G.slab.n) := by
    rw [← log_length G hp]
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h.ge) (Real.sqrt_nonneg _)
  have hs : AngularGeometry.one (G.phase.jet p θ).kappa = AngularGeometry.one (G.phase.jet p θ).U +
      AngularGeometry.one (G.phase.gradP θ G.phase.logn p) := by
    rw [← map_add]
    exact congrArg _ (sub_add_cancel (G.phase.jet p θ).kappa (G.phase.jet p θ).v).symm
  change G.phase.size p θ (AngularGeometry.one (G.phase.jet p θ).kappa) ≤ _
  rw [hs]
  exact (G.phase.size_add _ _).trans (add_le_add le_rfl hv)

end Lapse

section Norms

variable {S : ℝ}

/-- A continuous function on the closed chart agrees there with a Borel function. -/
private theorem borel {f : ℝ × X → ℝ} (hf : ContinuousOn f (ClosedData.cylinder 0 S X)) :
    ∃ g : ℝ × X → ℝ, Measurable g ∧ ∀ᵐ z ∂slab S, g z = f z := by
  classical
  have hm : MeasurableSet (ClosedData.cylinder 0 S X) := measurableSet_Icc.prod .univ
  exact ⟨(ClosedData.cylinder 0 S X).piecewise f fun _ => 0,
    hf.measurable_piecewise continuousOn_const hm,
    (RaySup.mem_strip S).mono fun z hz => piecewise_eq_of_mem _ _ _ hz⟩

/-- A constant has at most its value as norm in `L^∞_y L²_t` for `S ≤ 1`. -/
private theorem constant_Q (hS : S ≤ 1) (J : ℝ × X → ℝ) (c : ℝ≥0∞) :
    ChartNorm.Q.eval S J (fun _ => c) ≤ c := by
  refine essSup_le_of_ae_le c (.of_forall fun y => ?_)
  change timeSquare S (fun _ => c) y ≤ c
  rw [timeSquare,lintegral_const,Sharp.time_mass]
  refine (ENNReal.rpow_le_rpow (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr hS))
    (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_mul]
  norm_num

/-- The norm in `L^∞_y L²_t` of a function which exceeds another one by a constant. -/
private theorem excess_Q (hS : S ≤ 1) {a b : ℝ × X → ℝ} {c : ℝ≥0∞}
    (hb : ContinuousOn b (ClosedData.cylinder 0 S X)) (h : ∀ᵐ z ∂slab S, ‖a z‖ₑ ≤ ‖b z‖ₑ + c) :
    Sharp.Q S a ≤ Sharp.Q S b + c := by
  obtain ⟨g,hg,he⟩ := borel hb
  rw [← ChartNorm.Q_field (w := fun _ => 1) a,← ChartNorm.Q_field (w := fun _ => 1) b,
    ← ChartNorm.congr .Q (he.mono fun z hz => congrArg enorm hz)]
  refine (ChartNorm.mono_ae .Q (g := (fun z => ‖g z‖ₑ) + fun _ => c) ?_).trans
    ((ChartNorm.add_le .Q hg.enorm measurable_const).trans
      (add_le_add le_rfl (constant_Q hS _ c)))
  filter_upwards [he,h] with z h₁ h₂
  rw [Pi.add_apply,h₁]
  exact h₂

/-- The product of a function in `L²_y L^∞_t` and one in `L^∞_y L²_t` lies in `L²`. -/
private theorem product_slab {a b : ℝ × X → ℝ} (ha : ContinuousOn a (ClosedData.cylinder 0 S X))
    (hb : ContinuousOn b (ClosedData.cylinder 0 S X)) :
    eLpNorm (fun z => a z * b z) 2 (slab S) ≤ Sharp.xt S 2 ⊤ a * Sharp.Q S b := by
  obtain ⟨f,hf,hfa⟩ := borel ha
  obtain ⟨g,hg,hgb⟩ := borel hb
  have h := mixed_product (s := S) (M := 1) (J := fun _ => 1) (fun _ _ => le_rfl)
    hf.enorm hg.enorm
  have hw : weighted S (fun _ => 1) = slab S := by simp [weighted]
  have e₁ : ChartNorm.S.eval S (fun _ => 1) (fun z => ‖f z‖ₑ) = Sharp.xt S 2 ⊤ a := by
    rw [← ChartNorm.S_field (w := fun _ => 1)]
    exact ChartNorm.congr _ (hfa.mono fun z hz => congrArg enorm hz)
  have e₂ : ChartNorm.Q.eval S (fun _ => 1) (fun z => ‖g z‖ₑ) = Sharp.Q S b := by
    rw [← ChartNorm.Q_field (w := fun _ => 1)]
    exact ChartNorm.congr _ (hgb.mono fun z hz => congrArg enorm hz)
  have e₃ : ChartNorm.two.eval S (fun _ => 1) (fun z => ‖f z‖ₑ * ‖g z‖ₑ) =
      eLpNorm (fun z => a z * b z) 2 (slab S) := by
    simp only [ChartNorm.eval,power_two,hw,← enorm_mul]
    refine (eLpNorm_enorm _).trans (eLpNorm_congr_ae ?_)
    filter_upwards [hfa,hgb] with z h₁ h₂
    rw [h₁,h₂]
  rw [e₁,e₂,e₃] at h
  simpa using h

/-- A measurable function on the chart with a bound of its norm in `L²`. -/
private structure Square (f : ℝ × X → ℝ) (a : ℝ) : Prop where
  measurable : AEStronglyMeasurable f (slab S)
  nonneg : 0 ≤ a
  bound : eLpNorm f 2 (slab S) ≤ ENNReal.ofReal a

private theorem Square.add {f g : ℝ × X → ℝ} {a b : ℝ} (h : Square (S := S) f a)
    (h' : Square (S := S) g b) : Square (S := S) (fun z => f z + g z) (a+b) where
  measurable := h.measurable.add h'.measurable
  nonneg := add_nonneg h.nonneg h'.nonneg
  bound := by
    rw [ENNReal.ofReal_add h.nonneg h'.nonneg]
    exact (eLpNorm_add_le h.measurable h'.measurable one_le_two).trans
      (add_le_add h.bound h'.bound)

end Norms

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ)

/-- The supremum on the face for the area bounds a function almost everywhere in the chart. -/
private theorem bulk_top_ae {g : ℝ × Space → ℝ} {C : ℝ≥0∞} (h : F.bulk ⊤ g ≤ C) :
    ∀ᵐ z ∂slab S, ‖g (F.Φ z)‖ₑ ≤ C := by
  have hm : MeasurableSet (Icc 0 S ×ˢ (univ : Set X)) := measurableSet_Icc.prod .univ
  have hJ : AEMeasurable (fun z => ENNReal.ofReal (F.setting.J z))
      ((volume : Measure (ℝ × X)).restrict (Icc 0 S ×ˢ univ)) :=
    (F.setting.J_smooth.continuousOn.aemeasurable hm).ennreal_ofReal
  have h₁ : ∀ᵐ z ∂CutTrace.areaSlab F.setting, ‖(g ∘ F.Φ) z‖ₑ ≤ C := by
    rw [Face.bulk,eLpNorm_exponent_top] at h
    exact ae_le_eLpNormEssSup.mono fun z hz => hz.trans h
  rw [CutTrace.areaSlab,Sharp.slab_closed,ae_withDensity_iff' hJ] at h₁
  rw [Sharp.slab_closed]
  filter_upwards [h₁,ae_restrict_mem hm] with z hz hz'
  exact hz (ENNReal.ofReal_pos.mpr (F.setting.J_pos hz')).ne'

variable {K h η : ℝ} {prof : Heat.Profiles} (hb : F.Bounds K h η prof)
include hb

/-- The comparison constant and the size of a face with the bounds. -/
theorem constants : 1 ≤ K ∧ η ∈ Icc (0:ℝ) 1 :=
  have hs := hb.slices ⟨0,left_mem_Icc.mpr G.pos.le⟩
  ⟨hs.one,hs.size⟩

/-- `‖κ‖_{L^∞_y L²_t} ≤ Kη + K²η`. -/
theorem kappa_ray : F.rayQ (G.mag θ fun p => AngularGeometry.one (G.phase.jet p θ).kappa) ≤
    ENNReal.ofReal (K*η + K*(K*η)) := by
  obtain ⟨hK,hη⟩ := F.constants hb
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have h₀ : 0 ≤ K*η := mul_nonneg hK₀ hη.1
  have hU : F.rayQ (G.mag θ fun p => AngularGeometry.one (G.phase.jet p θ).U) ≤
      ENNReal.ofReal (K*η) := le_self_add.trans hb.sharp
  have hn : F.bulk ⊤ (fun p => G.slab.length p (G.slab.grad p G.slab.n)) ≤ ENNReal.ofReal (K*η) :=
    (sum_terms hb.ordinary).2.2.2.2.2.1
  rw [ENNReal.ofReal_add h₀ (mul_nonneg hK₀ h₀)]
  refine (excess_Q G.le_one (F.mag_continuousOn (barred_tensor G θ))
    (c := ENNReal.ofReal (K*(K*η))) ?_).trans (add_le_add hU le_rfl)
  filter_upwards [F.bulk_top_ae hn,RaySup.mem_strip S] with z h₁ h₂
  have hr := hb.lapse z h₂
  have h₃ : G.slab.length (F.Φ z) (G.slab.grad (F.Φ z) G.slab.n) ≤ K*η := by
    rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff h₀] at h₁
    exact (le_abs_self _).trans h₁
  have h₄ : (G.slab.n (F.Φ z))⁻¹ ≤ K := inv_le_of_inv_le₀ (zero_lt_one.trans_le hK) hr.1
  have h₅ := kappa_split G θ (p := F.Φ z) h₂.1
  have h₆ : (G.slab.n (F.Φ z))⁻¹ * G.slab.length (F.Φ z) (G.slab.grad (F.Φ z) G.slab.n) ≤
      K*(K*η) := mul_le_mul h₄ h₃ (Real.sqrt_nonneg _) hK₀
  have k₁ : 0 ≤ G.mag θ (fun p => AngularGeometry.one (G.phase.jet p θ).kappa) (F.Φ z) :=
    G.phase.size_nonneg _
  have k₂ : 0 ≤ G.mag θ (fun p => AngularGeometry.one (G.phase.jet p θ).U) (F.Φ z) :=
    G.phase.size_nonneg _
  rw [Function.comp_apply,Function.comp_apply,Real.enorm_of_nonneg k₁,Real.enorm_of_nonneg k₂,
    ← ENNReal.ofReal_add k₂ (mul_nonneg hK₀ h₀)]
  exact ENNReal.ofReal_le_ofReal (h₅.trans (add_le_add le_rfl h₆))

end Face

/-- The comparison function is small in `L²` over the face, for `dt dy` in the chart. The constant
depends on `K` alone. -/
theorem envelope_slab (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere}
    (F : Face G v θ) {h η : ℝ} {prof : Heat.Profiles}, F.Bounds K h η prof →
      ∀ ϑ : planeAt θ, ‖ϑ‖ = 1 →
        eLpNorm (G.envelope ϑ ∘ F.Φ) 2 (Sharp.slab S) ≤ ENNReal.ofReal (C*η) := by
  refine ⟨8 * |K| + |K| * (|K| + |K| * |K|),by positivity,fun {S G v θ} F {h η prof} hb ϑ hϑ => ?_⟩
  obtain ⟨hK,hη⟩ := F.constants hb
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have h₀ : 0 ≤ K*η := mul_nonneg hK₀ hη.1
  have hc : F.curvature ≤ ENNReal.ofReal (K*η) := hb.curvature
  rw [Face.curvature] at hc
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hd : ENNReal.ofReal (2*(K*η)) = 2 * ENNReal.ofReal (K*η) := by
    rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
  have bulk {g : ℝ × Space → ℝ} (hg : ContinuousOn (g ∘ F.Φ) (ClosedData.cylinder 0 S X))
      (hB : F.bulk 2 g ≤ ENNReal.ofReal (K*η)) : Square (S := S) (g ∘ F.Φ) (2*(K*η)) :=
    ⟨slab_measurable hg,mul_nonneg zero_le_two h₀,
      (F.slab_bulk hb.slices hb.small one_le_two (by norm_num) g).trans
        ((mul_le_mul' le_rfl hB).trans_eq hd.symm)⟩
  have abs {f : ℝ × X → ℝ} {a : ℝ} (hf : Square (S := S) f a) :
      Square (S := S) (fun z => |f z|) a :=
    ⟨hf.measurable.norm,hf.nonneg,(eLpNorm_norm f).trans_le hf.bound⟩
  have s₁ := abs (bulk (F.scalar_continuousOn (PhaseSlab.joint_slab (joint_rho (P := G.phase)) hθ))
    ((le_add_self.trans (le_self_add.trans le_self_add)).trans hc))
  have s₂ := abs (bulk (F.scalar_continuousOn (PhaseSlab.joint_slab
    (joint_sigma (P := G.phase) G.vacuum G.o) hθ)) ((le_add_self.trans le_self_add).trans hc))
  have s₃ := bulk (F.mag_continuousOn (screen_tensor (beta_screen G.phase) hθ))
    ((le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans hc)
  have s₄ := bulk (F.mag_continuousOn (G.incoming_tensor θ)) (sum_terms hb.ordinary).2.2.2.1
  have c₅ := F.mag_continuousOn (G.dchi_tensor ϑ)
  have c₆ := F.mag_continuousOn (screen_tensor (kappa_screen G.phase) hθ)
  have h₅ : F.rayMax (G.mag θ fun p => two (G.phase.dchi p θ (direction θ ϑ))) ≤
      ENNReal.ofReal (K*η) := le_self_add.trans (hb.angular ϑ hϑ)
  have h₆ := F.kappa_ray hb
  have s₅ : Square (S := S) (fun z =>
      G.mag θ (fun p => two (G.phase.dchi p θ (direction θ ϑ))) (F.Φ z) *
        G.mag θ (fun p => AngularGeometry.one (G.phase.jet p θ).kappa) (F.Φ z))
          (K*η*(K*η + K*(K*η))) := by
    refine ⟨slab_measurable (c₅.mul c₆),by positivity,(product_slab c₅ c₆).trans ?_⟩
    rw [ENNReal.ofReal_mul h₀]
    exact mul_le_mul' h₅ h₆
  have s := (((s₁.add s₂).add s₃).add s₄).add s₅
  refine (eLpNorm_congr_ae (.of_forall fun z => ?_)).trans_le
    (s.bound.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [Function.comp_apply,Geometry.envelope]
    simp only [Function.comp_apply]
  rw [abs_of_nonneg hK₀]
  have h₇ : K*η*(K*η + K*(K*η)) ≤ K*(K + K*K)*η := by
    have : K*η*(K*η + K*(K*η)) = K*(K + K*K)*η*η := by ring
    rw [this]
    exact mul_le_of_le_one_right (by have := hη.1; positivity) hη.2
  linarith [h₇]

end Curvature.Optical.MassiveShear
