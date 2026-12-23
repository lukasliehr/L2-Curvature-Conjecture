import Curvature.Optical.Buffer.Angular.Fields
import Curvature.Optical.Buffer.Angular.First
import Curvature.Optical.MassiveShear.Prefix.Rays

/-!
# The angular rows and the lapse of a prefix face

For Theorem `st:fd115-2:massive`. Item 4 of `st:a19-massive-shear:setting` bounds `D_ωχ` and
`𝐃_P(D_ωN)` in the ray norm of a face. The broad transfer theorem gives these bounds in the optical
chart, and the graph chart costs the factor `2√K`. The Gram form of `D_ωN` is at most `2` by the
prepared buffer, which gives the velocity. The lapse row of the sharp prefix bounds `|∇n|`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space planeAt)
open Buffer (AngularChoices AngularPrefix SameSlab transferConst transfer_row)
open Dispersive (angularD)
open Sharp (X)

section Top

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ)

/-- A pointwise bound on the closed slab bounds the essential supremum on the face. -/
theorem bulk_top_le {g : ℝ × Space → ℝ} {c : ℝ} (h : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → |g p| ≤ c) :
    F.bulk ⊤ g ≤ ENNReal.ofReal c := by
  have h₁ : ∀ᵐ z ∂CutTrace.areaSlab F.setting, z ∈ ClosedData.cylinder 0 S X :=
    (withDensity_absolutelyContinuous _ _).ae_le (Sharp.slab_closed S ▸
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ))
  rw [Face.bulk,eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (h₁.mono fun z hz => h (F.Φ z) hz.1)

end Top

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : AngularChoices p₀} {S h η K v : ℝ}
    (D : AngularPrefix P S h η) {θ : Sphere} (F : Face (base D) v θ)

/-- The derivative of the normal in a round direction is a slice vector. -/
theorem turn_eq {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) (ϑ : planeAt θ) :
    (base D).phase.W q θ (direction θ ϑ) = ((0:ℝ),D.buffer.dN q θ ϑ) := by
  refine (angular_direction _ θ ϑ).trans ?_
  exact PhaseSlab.angularD_clm (ContinuousLinearMap.inr ℝ ℝ Space)
    (PhaseSlab.normal_smooth D.buffer.phase hq (mem_univ θ)) ϑ

/-- Item 4 of the setting on the velocity. -/
theorem velocity_le (ϑ : planeAt θ) (hϑ : ‖ϑ‖ = 1) :
    F.bulk ⊤ ((base D).speed ϑ) ≤ ENNReal.ofReal 2 := by
  refine bulk_top_le F fun q hq => ?_
  have h₁ := ((D.fields.2.2.1 q.1 hq q.2 θ).2.2.1 ϑ).2
  rw [hϑ,one_pow,mul_one] at h₁
  have h₂ : (base D).speed ϑ q = √(D.buffer.G q θ ϑ ϑ) := by
    rw [Geometry.speed,turn_eq D hq]
    rfl
  rw [h₂,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt h₁).trans (Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩)

/-- The length of `𝐃_P(D_ωN)` in the two conventions. -/
theorem screen_turn {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) (ϑ : planeAt θ) :
    screenSize (base D).phase q θ (dA (base D).phase q θ (direction θ ϑ)) =
      (bufferFace v θ).screenA D.buffer.toBufferSlab ϑ q := by
  obtain ⟨b,-,-,hb,-⟩ := FixedFace.observer_frame (P := D.buffer.phase) hq (mem_univ θ)
  have hs : D.buffer.phase.ScreenPair q θ (D.buffer.phase.somePair q θ) := by
    have h : ∃ g, D.buffer.phase.ScreenPair q θ g := ⟨_,hb⟩
    rw [PositivePhase.somePair,dif_pos h]
    exact h.choose_spec
  have hc : D.buffer.slab.cov q (fun p => (base D).phase.W p θ (direction θ ϑ)) =
      D.buffer.slab.cov q fun p => ((0:ℝ),D.buffer.dN p θ ϑ) :=
    SameSlab.cov (D := D.buffer.slab) (D' := D.buffer.slab) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ hq
      fun p hp => turn_eq D hp ϑ
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (fun X => PhaseSlab.vsize D.buffer.slab q X ^ 2) ?_
  change D.buffer.slab.cov q (fun p => (base D).phase.W p θ (direction θ ϑ))
    (D.buffer.phase.proj q θ (D.buffer.phase.somePair q θ i)) = _
  rw [hc,hs.fix hq (mem_univ θ)]
  rfl

/-- Item 4 of the setting on the angular derivatives. -/
theorem angular_le (hK : 1 ≤ K) (hJ : ∀ y, K⁻¹ ≤ F.setting.J (0,y)) (ϑ : planeAt θ)
    (hϑ : ‖ϑ‖ = 1) : F.angular ϑ ≤
      ENNReal.ofReal (2*√K) * ENNReal.ofReal (transferConst P.Kb P.par.Λ * η) := by
  let f := bufferFace v θ
  let N := D.signed f
  let I := N.direction ϑ hϑ
  have h₀ := transfer_row P.one_le_Kb D.buffer.one_le_Λ I (D.angularCaps f.θ (-f.v) f.a ϑ hϑ).2
  have hr (m : FixedFace.TurnLength) {g : ℝ × Space → ℝ}
      (hg : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → |g p| ≤ I.length m p) :
      F.rayMax g ≤ ENNReal.ofReal (2*√K) * I.norm univ .S m := by
    have h₁ : ContinuousOn (fun q => ENNReal.ofReal (I.length m q))
        (Icc 0 S ×ˢ (univ : Set Space)) :=
      ENNReal.continuous_ofReal.comp_continuousOn (I.length_continuousOn m)
    have h₂ := rayMax_le F D.buffer.charts hK hJ (N.face_continuous h₁).1 (g := g) fun p hp =>
      (Real.enorm_eq_ofReal_abs _).trans_le (ENNReal.ofReal_le_ofReal (hg p hp))
    exact h₂.trans_eq (congrArg _ (N.norm_direction ϑ hϑ (m := m) fun _ _ => rfl).1)
  have h₁ : F.rayMax ((base D).mag θ fun p => two ((base D).phase.dchi p θ (direction θ ϑ))) ≤
      ENNReal.ofReal (2*√K) * I.norm univ .S .C := hr .C fun p hp => by
    have h := N.screenChi_eq ϑ hϑ hp
    exact (abs_of_nonneg (PositivePhase.size_nonneg _ _)).trans_le h.le
  have h₂ : F.rayMax (fun p => screenSize (base D).phase p θ
      (dA (base D).phase p θ (direction θ ϑ))) ≤ ENNReal.ofReal (2*√K) * I.norm univ .S .DW :=
    hr .DW fun p hp => by
      refine (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le ?_
      exact (screen_turn D (v := v) hp ϑ).trans_le (N.screenA_le ϑ hϑ hp)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_add]
  exact mul_le_mul_right ((add_le_add le_rfl (le_self_add.trans le_self_add)).trans h₀) _

/-- The supremum of the lapse gradient. -/
theorem gradient_le : F.bulk ⊤ (fun p => D.buffer.slab.length p (D.buffer.slab.grad p
    D.buffer.slab.n)) ≤ ENNReal.ofReal (P.Ks * η) := by
  have H := realizes D θ
  have h₀ := (le_self_add.trans ((D.sharp.positive D.time.1).bounds NormalData.minus θ 0).lapse)
  have hη : 0 ≤ P.Ks * η := mul_nonneg (zero_le_one.trans P.one_le_Ks) D.size.1.le
  refine bulk_top_le F fun q hq => ?_
  refine (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le ?_
  refine (ENNReal.ofReal_le_ofReal_iff hη).mp (le_trans (le_of_eq ?_) ((le_iSup₂
    (f := fun p (_ : p ∈ ClosedData.cylinder 0 S Space) =>
      ENNReal.ofReal ((branch D θ).spatialLength p)) q ⟨hq,mem_univ _⟩).trans h₀))
  have h₁ : (branch D θ).d.ambient.h q.1 = D.buffer.slab.h q.1 := H.slices q.1 hq
  have h₂ : (fun y => (branch D θ).d.ambient.n (q.1,y)) = fun y => D.buffer.slab.n (q.1,y) :=
    funext fun y => H.lapse (q.1,y) hq
  rw [Bootstrap.Branch.spatialLength,h₁,h₂]
  rfl

end Curvature.Optical.MassiveShear.Prefix
