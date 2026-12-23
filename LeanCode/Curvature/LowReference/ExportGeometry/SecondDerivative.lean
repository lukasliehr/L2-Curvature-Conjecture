import Curvature.LowReference.ExportGeometry.Observer
import Curvature.Optical.Alignment.Component
import Curvature.Recovery.TimeWord.FrameDerivative
import Curvature.Registration.TiltedK.Regular

/-!
# The spacetime derivative of the second form

For `st:fd180-6:geometry`. The second form is extended by zero in the normal slots and
differentiated with the spacetime connection. In the adapted frame the entries of the derivative
are `e_l(k_K) - A_l^c_{K_j} k_{K[j ↦ c]}`, on the spacetime and in the labels. The frame, the
connection and the extended form correspond under the labels, so the observer lengths agree.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.ExportGeometry

open Bel (ChartPoint)
open Function (update)
open Harmonic (X)
open Observer (OrthoFrame)
open Optical.AngularGeometry.NormalSlab (eval_rule)
open Optical.Lapse (Framed slab)
open Recovery.Conversion (entry entry_components entry_derivative entry_smooth)
open ReferenceLapse (ambientDerivative ambientLength)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)
local notation "b₄" => finBasis ℝ (EuclideanSpace ℝ (Fin 4))

universe u

section Labels

variable {a : ℝ} (B : Framed a) {z : ChartPoint}

/-- The adapted frame is orthonormal for the observer metric. -/
theorem framed_observer (hz : z ∈ slab a) :
    OrthoFrame (Optical.PhaseSlab.observer B.product z).toBilinForm (B.frame z) := by
  obtain ⟨b,h₀,hs,hb⟩ :=
    Optical.PhaseSlab.adapted_frame B.product (p := z) hz.1 (B.leafFrame_ortho hz)
  have h : b = B.frame z := Basis.eq_of_apply_eq fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h₀.trans (B.adapted z hz).symm
    · rw [hs j,B.leafFrame_apply hz]
      exact (B.frame_succ hz j).symm
  rwa [h] at hb

/-- The entries of the extended second form in the adapted frame of the labels. -/
def labelSecond (K : Fin 2 → Fin 4) (z : ChartPoint) : ℝ :=
  ReferenceLapse.extendedSecond B.product z fun i => B.e (K i) z

theorem labelSecond_apply (K : Fin 2 → Fin 4) (z : ChartPoint) :
    labelSecond B K z = B.k z (B.e (K 0) z).2 (B.e (K 1) z).2 := B.product_k z _ _

/-- The derivative of the extended second form in the adapted frame of the labels. -/
theorem label_derivative (hz : z ∈ slab a) (l : Fin 4) (K : Fin 2 → Fin 4) :
    B.product.covT z (ReferenceLapse.extendedSecond B.product) (B.e l z)
      (fun i => B.e (K i) z) = fderivWithin ℝ (labelSecond B K) (slab a) z (B.e l z) -
        ∑ j, ∑ c, B.A l z c (K j) * labelSecond B (update K j c) z := by
  have h := eval_rule (D := B.product) (p := z) (Y := fun i => B.e (K i))
    (ReferenceLapse.extendedSecond_smooth B.product)
    (fun i => Optical.Alignment.smoothVector_space (B.e_smooth (K i))) hz.1 (B.e l z)
  rw [eq_sub_iff_add_eq]
  refine Eq.trans (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)) h.symm
  rw [B.product_cov,B.derivative_frame]
  let T := (ReferenceLapse.extendedSecond B.product z).toMultilinearMap
  let m : Fin 2 → ChartPoint := fun i => B.e (K i) z
  change _ = T (update m j (∑ c, B.Aform z (B.e l z) c (K j) • B.e c z))
  rw [T.map_update_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [T.map_update_smul,smul_eq_mul]
  exact congrArg (B.Aform z (B.e l z) c (K j) * T ·)
    (funext fun i => Function.apply_update (fun _ c => B.e c z) K j c i)

end Labels

section Spacetime

variable (S : Strategy.Slab.{u})

/-- The entries of the extended second form in the frame of the spacetime. -/
def spaceSecond (K : Fin 2 → Fin 4) (p : S.M) : ℝ :=
  Registration.extendedSecond A₄ S.metric S.t p (S.e (K 0) p) (S.e (K 1) p)

variable (Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {z : ChartPoint}

/-- The spatial projection of the frame in the labels. -/
theorem projection_push (hz : z ∈ slab S.τ) (μ : Fin 4) :
    Registration.spatialProjection A₄ S.g S.t (S.coords Ψ z) (S.e μ (S.coords Ψ z)) =
      Optical.Lapse.Labels.push A₄ S.g S.t (S.coords Ψ) z (0,((S.framed Ψ).e μ z).2) := by
  have hn : S.e 0 (S.coords Ψ z) = normal A₄ S.g S.t (S.coords Ψ z) := S.first _
  refine Fin.cases ?_ (fun i => ?_) μ
  · have hT : ((S.framed Ψ).e 0 z).2 = 0 :=
      (congrArg Prod.snd ((S.framed Ψ).adapted z hz)).trans rfl
    have h₀ : S.g (S.coords Ψ z) (S.e 0 (S.coords Ψ z)) (S.e 0 (S.coords Ψ z)) = -1 :=
      S.gram _ 0 0
    rw [hT,show ((0:ℝ),(0:X)) = 0 from rfl,map_zero,Registration.spatialProjection,← hn,h₀,
      neg_one_smul,add_neg_cancel]
  · have h₀ : S.g (S.coords Ψ z) (S.e i.succ (S.coords Ψ z)) (S.e 0 (S.coords Ψ z)) = 0 :=
      (S.gram _ i.succ 0).trans (if_neg (Fin.succ_ne_zero i))
    have he : Optical.Lapse.Labels.push A₄ S.g S.t (S.coords Ψ) z ((S.framed Ψ).e i.succ z) =
        S.e i.succ (S.coords Ψ z) :=
      Optical.Lapse.Labels.e_push (P := S.coords_product Ψ) (C := S.setting) hz i.succ
    rw [Registration.spatialProjection,← hn,h₀,zero_smul,add_zero,
      ← (S.framed Ψ).e_succ hz i,he]

/-- The entries of the extended second form agree in the labels. -/
theorem second_push (hz : z ∈ slab S.τ) (K : Fin 2 → Fin 4) :
    labelSecond (S.framed Ψ) K z = spaceSecond S K (S.coords Ψ z) := by
  rw [labelSecond_apply,spaceSecond,Registration.extendedSecond,projection_push S Ψ hz,
    projection_push S Ψ hz]
  exact Optical.Lapse.Labels.k_push (S.coords_product Ψ) hz _ _

variable {S} {h : SmoothMetric A₄ S.g} (ha : HasChartExtensions A₄ A₄ (id : S.M → S.M))
    {F : Cap.Ambient A₄ S.M 0 2} (hF : Coarea.RegularTensor A₄ b₄ ∞ F) {q : ℝ}
    (hq : ∀ K p, entry S.e F K p = q * spaceSecond S K p)
include hq

/-- The derivative of a multiple of the extended second form has the entries of the labels. -/
theorem derivative_push (hz : z ∈ slab S.τ) (N : Fin 3 → Fin 4) :
    entry S.e (Cap.derivative ha h hF) N (S.coords Ψ z) =
      q * ambientDerivative (S.framed Ψ).product z fun i => (S.framed Ψ).e (N i) z := by
  let l := N 0
  let K : Fin 2 → Fin 4 := Fin.tail N
  have hN : N = Fin.cons l K := (Fin.cons_self_tail N).symm
  have h₁ : entry S.e (Cap.derivative ha h hF) (Fin.cons l K) (S.coords Ψ z) =
      S.d l (entry S.e F K) (S.coords Ψ z) - ∑ j, ∑ c,
        S.setting.A l (S.coords Ψ z) c (K j) * entry S.e F (update K j c) (S.coords Ψ z) :=
    entry_derivative ha h (ρ := fun l c i p => S.setting.A l p c i)
      (fun l i p => S.setting.derivative_frame p (S.e l p) i) hF S.smooth l K (S.coords Ψ z)
  have h₂ : ambientDerivative (S.framed Ψ).product z (fun i => (S.framed Ψ).e (N i) z) = _ :=
    label_derivative (S.framed Ψ) hz l K
  have hs : SmoothScalar A₄ (entry S.e F K) := entry_smooth ha h S.smooth hF K
  have h₃ := S.framed_D Ψ hs (f := q • labelSecond (S.framed Ψ) K) (fun y hy => by
      rw [Pi.smul_apply,smul_eq_mul,hq,second_push S Ψ hy]) hz l
  rw [fderivWithin_const_smul_field q
    (Optical.Lapse.Labels.slab_unique S.positive z hz)] at h₃
  rw [hN,h₁,← hN,h₂,mul_sub]
  refine congrArg₂ (· - ·) h₃.symm ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hA : (S.framed Ψ).A l z = S.setting.A l (S.coords Ψ z) :=
    Optical.Lapse.Labels.A_push hz l
  rw [hq,second_push S Ψ hz,hA]
  exact mul_left_comm _ _ _

/-- The observer length of the derivative is the one in the labels, for both unit normals. -/
theorem derivative_length (hz : z ∈ slab S.τ) (hg : IsLorentzian A₄ S.g) (hr : q * q = 1)
    {T : TangentSpace A₄ (S.coords Ψ z)} (ht : S.g (S.coords Ψ z) T T = -1)
    (hT : T = q • normal A₄ S.g S.t (S.coords Ψ z)) :
    hg.observerNorm ht (Cap.derivative ha hg.toSmoothMetric hF (S.coords Ψ z)) =
      ambientLength (S.framed Ψ).product z := by
  have h₀ : S.g (S.coords Ψ z) (S.e 0 (S.coords Ψ z)) (S.e 0 (S.coords Ψ z)) = -1 :=
    S.gram _ 0 0
  have h₁ : T = q • S.e 0 (S.coords Ψ z) := hT.trans (congrArg (q • ·) (S.first _).symm)
  rw [observer_norm_even hg h₀ ht hr h₁]
  suffices h : hg.observerNorm h₀ (Cap.derivative ha hg.toSmoothMetric hF (S.coords Ψ z)) ^ 2 =
      ambientLength (S.framed Ψ).product z ^ 2 from
    (sq_eq_sq₀ (Real.sqrt_nonneg _) (Optical.PhaseSlab.size_nonneg _ _)).mp h
  rw [hg.observerNorm_sq,hg.observerSquared_ortho h₀ (S.orthonormal _) rfl,ambientLength,
    Optical.PhaseSlab.size_sq _ (p := z) hz.1 (framed_observer _ hz),Fintype.sum_prod_type,
    Fintype.sum_unique]
  refine Finset.sum_congr rfl fun N _ => ?_
  have h₂ := entry_components (e := S.e) (F := Cap.derivative ha hg.toSmoothMetric hF)
    (S.frame (S.coords Ψ z)) (fun _ => rfl) N
  have h₃ (w : Fin 0 → Fin 4) : Tensor.components (S.frame (S.coords Ψ z)) 0 (2+1)
      (Cap.derivative ha hg.toSmoothMetric hF (S.coords Ψ z)) (w,N) =
        q * ambientDerivative (S.framed Ψ).product z fun i => (S.framed Ψ).e (N i) z := by
    rw [Subsingleton.elim w Fin.elim0,← h₂]
    exact derivative_push Ψ ha hF hq hz N
  refine (congrArg (· ^ 2) (h₃ _)).trans ?_
  rw [mul_pow,sq q,hr,one_mul,Real.norm_eq_abs,sq_abs]
  rfl

end Spacetime

section Sign

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] {g : BilinearField I M}

/-- The derivative of a vector field is linear over the constants. -/
theorem derivative_constant (hg : SmoothMetric I g) (q : ℝ) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (u : TangentSpace I p) :
    hg.vectorDerivative (fun p => q • Y p) p u = q • hg.vectorDerivative Y p u := by
  have he : vectorEntry I p (fun p => q • Y p) = q • vectorEntry I p Y :=
    funext fun y => map_smul _ _ _
  have hp := mem_extChartAt_source (I := I) p
  have hd := fderivWithin_const_smul_field (f := vectorEntry I p Y) q
    (uniqueDiffOn_extChartAt_target p _ ((extChartAt I p).map_source hp))
  apply (chartD_invertible I hp).injective
  rw [map_smul]
  simp only [SmoothMetric.vectorDerivative,vectorDerivativeInChart,
    ContinuousLinearMap.comp_apply,(chartD_invertible I hp).self_apply_inverse,he,hd,add_apply,
    smul_apply,ContinuousLinearMap.flip_apply,map_smul,smul_add]

/-- The extended second form is odd in the unit normal. -/
theorem extended_sign (hg : IsLorentzian I g) {t t' : M → ℝ} {q : ℝ} (hr : q * q = 1)
    (hn : ∀ p, normal I g t' p = q • normal I g t p) (p : M) (u v : TangentSpace I p) :
    Registration.extendedSecond I hg t' p u v = q * Registration.extendedSecond I hg t p u v := by
  have hP (w : TangentSpace I p) : Registration.spatialProjection I g t' p w =
      Registration.spatialProjection I g t p w := by
    rw [Registration.spatialProjection,Registration.spatialProjection,hn,map_smul,smul_eq_mul,
      smul_smul,mul_right_comm,hr,one_mul]
  rw [Registration.extendedSecond,Registration.extendedSecond,hP,hP,SmoothMetric.secondForm,
    SmoothMetric.secondForm,show normal I g t' = fun p => q • normal I g t p from funext hn,
    derivative_constant,map_smul,smul_apply,smul_eq_mul,mul_neg]

end Sign

end Curvature.LowReference.ExportGeometry

namespace Curvature.LowReference.Selected.SelectedProduct

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Bel (ChartPoint)
open Export
open ExportGeometry
open Harmonic (X)
open Initial.Annulus (Parameters)
open Registration.UnitTime (domain sign)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4
local notation "b₄" => finBasis ℝ (EuclideanSpace ℝ (Fin 4))

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P}
    (R : SelectedProduct.{u} N D 1) (b : Bool)

/-- The length `|𝐃k|` of the export in the labels. -/
theorem exported_derivative {z : ChartPoint} (hz : z ∈ Optical.Lapse.slab 1) :
    Registration.dkLength A₄ (R.exported b).C.metric (R.exported b).τ (R.exported b).C.atlas
      (R.exported b).C.timelike (R.slab.coords R.label z) =
        ReferenceLapse.ambientLength (R.slab.framed R.label).product z := by
  have hr := Registration.extendedSecond_regular A₄ (R.exported b).C.metric (R.exported b).τ
    (R.exported b).C.atlas (R.exported b).C.clock (R.exported b).C.timelike b₄
  have hn (q : R.M) : normal A₄ R.slab.g (R.exported b).τ q =
      sign b • normal A₄ R.slab.g R.slab.t q := R.exported_normal b q
  refine (Registration.dkLength_eq A₄ (R.exported b).C.metric (R.exported b).τ
    (R.exported b).C.atlas (R.exported b).C.timelike hr _).trans ?_
  refine derivative_length (S := R.slab) R.label (R.exported b).C.atlas hr (q := sign b)
    (fun K q => ?_) hz R.slab.metric (sign_square b) _ (hn _)
  exact (Registration.extendedSecondField_value A₄ (R.exported b).C.metric (R.exported b).τ q _
    _).trans (extended_sign R.slab.metric (sign_square b) hn q _ _)

/-- The norm of `𝐃k` on the fibre at `τ` is the one of the framed product at `qτ`. -/
theorem exported_dkSize (s : domain b) : (R.exported b).dkSize s =
    (R.slab.framed R.label).sliceNorm (R.slab.framed R.label).ambientSecond 2
      (sign b * s.val) := by
  have h := R.exported_match b R.label_prefix s
  refine (h.norm _ 2).trans (Eq.trans ?_
    (Optical.Lapse.Framed.sliceNorm_eq (R.slab.framed R.label) h.time _ 2).symm)
  refine congrArg (fun f => eLpNorm f 2 _) (funext fun x => ?_)
  have hz : ((sign b * s.val,x) : ChartPoint) ∈ Optical.Lapse.slab 1 := ⟨h.time,mem_univ x⟩
  have he : ((R.exported b).label s x).val = R.slab.coords R.label (sign b * s.val,x) :=
    (R.exported_value b s x).trans (R.coords_eq hz).symm
  exact (congrArg (Registration.dkLength A₄ (R.exported b).C.metric (R.exported b).τ
    (R.exported b).C.atlas (R.exported b).C.timelike) he).trans (R.exported_derivative b hz)

end Curvature.LowReference.Selected.SelectedProduct
