import Curvature.Aggregation.AngularProducts.Field
import Curvature.FIO.Face.SourceDerivative

/-!
# The face estimates of field (4)

Definition `st:angular:products`. The bounds of the field on the individual caps and own faces give
the hypotheses of `st:p1-source:derivative` at every angle, since the closed caps cover the sphere
at every scale. Hence `Θ = χ + k_P`, `α = ∇_NN`, `ℓ = ∇log n` and `d` have the size `η` on every
face in `L²`, `L⁴` and `L⁶`, and `b^m Lf` has the size `e` in `L³` for the powers `|m| ≤ 3`. The
constant is fixed after the choices of the prefix and the constants of the field. The essential own
norms of the transport records are at most the suprema over all faces.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (CapField)
open FIO.Face (AngleBounds prefixSource thetaLength turnLength)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open Optical.Buffer (ordinaryLength)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
    {κ : ProductConstants} {Xo Yo : Event → Sphere → Tensor Space 0 2} {lo hi : ℝ}

/-! ### The derivative of the normal in projected slots -/

/-- Since `N = L - T`, the screen derivative `Θ(Y,Z) = g(∇_{ΠY}N,ΠZ)` is `χ + k_P` in projected
slots. -/
theorem SignedPrefix.theta_eq (X : SignedPrefix C S η) {q : Event} (hq : q.1 ∈ Icc 0 S)
    (θ : Sphere) (Y Z : Space) : Canonical.Theta X.phase q θ Y Z =
      Canonical.chi X.phase q θ Y Z + X.datum.slab.k q (PhaseSlab.projN X.phase q θ Y)
        (PhaseSlab.projN X.phase q θ Z) := by
  have hT (W : Space) : X.datum.slab.metric q (X.datum.slab.T q) ((0:ℝ),W) = 0 := by
    rw [PhaseSlab.metric_slice]
    change -(X.datum.slab.n q)^2 * (X.datum.slab.n q)⁻¹ * 0 + X.datum.slab.slice q 0 W = 0
    rw [mul_zero,map_zero,zero_add]
    rfl
  have h := (Single.normal_values X.phase θ (p := q) hq
    ((0:ℝ),PhaseSlab.projN X.phase q θ Y)).2 _ (hT (PhaseSlab.projN X.phase q θ Z))
  have hp (W : Space) : (X.phase.jet q θ).proj ((0:ℝ),W) =
      ((0:ℝ),PhaseSlab.projN X.phase q θ W) := PhaseSlab.proj_slice X.phase W
  refine h.trans ?_
  change _ = (X.phase.jet q θ).chi (0,Y) (0,Z) + (X.phase.jet q θ).k
    (0,PhaseSlab.projN X.phase q θ Y) (0,PhaseSlab.projN X.phase q θ Z)
  rw [Jet.chi_apply,Jet.k_apply,hp,hp,sub_apply,map_sub,sub_apply]
  exact sub_eq_add_neg _ _

/-- The lengths of `Θ`, `α = ∇_NN` and `ℓ = ∇log n` are the ones of the face lists. -/
theorem SignedPrefix.theta_length (X : SignedPrefix C S η) {q : Event} (hq : q.1 ∈ Icc 0 S)
    (θ : Sphere) :
    Canonical.len X.datum.slab q (two (Canonical.Theta X.phase q θ)) = thetaLength X.phase θ q ∧
    X.datum.slab.length q (Canonical.alpha X.phase q θ) = turnLength X.phase θ q ∧
    X.datum.slab.length q (Canonical.logGrad X.datum.slab q) =
      ordinaryLength X.phase θ .acc q := by
  refine ⟨?_,rfl,rfl⟩
  have hl := X.phase.laws hq (mem_univ θ)
  have h := X.charted.size_pull hq θ
    (F := two ((X.phase.jet q θ).chi + (X.phase.jet q θ).eta)) (by
      refine ContinuousMultilinearMap.ext fun m => ?_
      change (X.phase.jet q θ).chi ((X.phase.jet q θ).proj (m 0)) ((X.phase.jet q θ).proj (m 1)) +
          (X.phase.jet q θ).eta ((X.phase.jet q θ).proj (m 0)) ((X.phase.jet q θ).proj (m 1)) =
        (X.phase.jet q θ).chi (m 0) (m 1) + (X.phase.jet q θ).eta (m 0) (m 1)
      rw [hl.chi_proj_left,hl.chi_proj_right,Jet.eta_apply,Jet.eta_apply,hl.proj_proj,
        hl.proj_proj])
  refine Eq.trans ?_ h.symm
  refine congrArg (Canonical.len X.datum.slab q) (ContinuousMultilinearMap.ext fun m => ?_)
  refine (X.theta_eq hq θ (m 0) (m 1)).trans ?_
  change _ = (X.phase.jet q θ).chi (0,m 0) (0,m 1) + (X.phase.jet q θ).eta (0,m 0) (0,m 1)
  have hp (W : Space) : (X.phase.jet q θ).proj ((0:ℝ),W) =
      ((0:ℝ),PhaseSlab.projN X.phase q θ W) := PhaseSlab.proj_slice X.phase W
  rw [Jet.eta_apply,hp,hp]
  rfl

/-! ### The hypotheses of the face lemma -/

/-- The essential own norms of a transport record are at most the suprema over all angles and
levels. -/
theorem CapChoice.own_le (s : CapChoice X) {K : ℝ} (hK : X.ComparedAt K) (h : s.Chord K)
    {W : Type*} [NormedAddCommGroup W] (d : ℝ≥0∞) (F : Event → Sphere → W) :
    (s.transportCap hK h).own d F ≤ X.charted.own univ d F :=
  (X.charted.own_le (B := (s.transportCap hK h).cap) Metric.isClosed_closedBall.measurableSet d
    F).trans (iSup₂_le fun θ _ => le_iSup₂_of_le θ (mem_univ θ) le_rfl)

namespace ProductField

/-- At every angle the trace bound of the transport records and the own-face bounds of the field are
the hypotheses of `st:p1-source:derivative`, with a constant which covers both. -/
theorem angle_bounds (h : ProductField κ X Xo Yo lo hi) (θ : Sphere) :
    AngleBounds X (max κ.Ktr κ.K₁) θ := by
  have hη : 0 ≤ η := X.size.1.le
  have h₁ : κ.Ktr * η ≤ max κ.Ktr κ.K₁ * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη
  have h₂ : κ.K₁ * η ≤ max κ.Ktr κ.K₁ * η := mul_le_mul_of_nonneg_right (le_max_right _ _) hη
  have hf (Z : CapField) {F : Event → ℝ}
      (hF : ∀ q : Event, q.1 ∈ Icc 0 S → F q = X.charted.size Z q θ) (v : ℝ) (d : ℝ≥0∞)
      (hd : d ∈ ({2,4,6} : Set ℝ≥0∞)) :
      eLpNorm F d (X.faceMeasure v θ) ≤ ENNReal.ofReal (max κ.Ktr κ.K₁ * η) := by
    rw [eLpNorm_congr_ae ((FIO.Face.prefix_ae (X := X) v θ).mono fun q hq => hF q hq)]
    exact ((X.charted.face_le_own (mem_univ θ) v d (X.charted.size Z)).trans
      (h.own Z d hd)).trans (ENNReal.ofReal_le_ofReal h₂)
  refine ⟨fun q hq => ?_,hf .chi fun q hq => X.charted.ordinary_chi hq θ,
    hf .d fun q hq => X.charted.ordinary_d hq θ,hf .k fun q hq => X.charted.ordinary_k hq θ,
    hf .zeta fun q hq => X.charted.ordinary_zeta hq θ,
    hf .alpha fun q hq => (X.charted.size_alpha hq θ).symm⟩
  obtain ⟨s,hj,-,-,hs⟩ := exists_capChoice (X := X) 0 0 θ
  have hθ : θ ∈ s.weighted.cap := by
    rw [s.weighted_spec.1,hj]
    exact hs
  exact ((h.caps s).transport.first.trace q hq θ hθ).trans h₁

/-- Since the closed caps cover the sphere, the own `L²` bounds of `Nτ` and of the screen
derivatives in the geometric records hold with the supremum over all angles and levels. The bounds
of `k` in the slab and of `∇log n` do not depend on a cap. -/
theorem slopes_everywhere (h : ProductField κ X Xo Yo lo hi) :
    (∀ Z : CapInputs.SlopeField,
      X.charted.own univ 2 (X.charted.slope Z) ≤ ENNReal.ofReal (κ.K₁ * η)) ∧
    eLpNorm (fun q => Canonical.len X.datum.slab q (two (X.datum.slab.k q))) 6 X.dV +
        (⨆ q ∈ {q : Event | q.1 ∈ Icc 0 S},
          ‖X.datum.slab.length q (Canonical.logGrad X.datum.slab q)‖ₑ) ≤
      ENNReal.ofReal (κ.K₁ * η) := by
  refine ⟨fun Z => iSup₂_le fun θ _ => ?_,?_⟩
  · obtain ⟨s,hj,-,-,hs⟩ := exists_capChoice (X := X) 0 0 θ
    have hθ : θ ∈ s.weighted.cap := by
      rw [s.weighted_spec.1,hj]
      exact hs
    exact (le_iSup₂_of_le (f := fun θ (_ : θ ∈ s.weighted.cap) =>
      ⨆ v, eLpNorm (fun q => X.charted.slope Z q θ) 2 (X.charted.face v θ)) θ hθ le_rfl).trans
        ((h.caps s).geometry.slope Z)
  · obtain ⟨θ⟩ : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    obtain ⟨s,-⟩ := exists_capChoice (X := X) 0 0 θ
    exact (h.caps s).geometry.bulk

/-- The full face estimates at the exponents `2, 4, 6` and the `L³` bound of `b^m Lf` for the listed
powers `m = -3,…,3`, on every face. The constant depends only on the choices of the prefix and the
constants of the field. -/
theorem exists_face_constant (C : PrefixChoices p) (κ : ProductConstants) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ {S η : ℝ} {X : SignedPrefix C S η}
      {Xo Yo : Event → Sphere → Tensor Space 0 2} {lo hi : ℝ},
      ProductField κ X Xo Yo lo hi → ∀ (θ : Sphere) (v : ℝ),
      (∀ d ∈ ({2,4,6} : Set ℝ≥0∞),
        eLpNorm (fun q => Canonical.len X.datum.slab q (two (Canonical.Theta X.phase q θ))) d
            (X.faceMeasure v θ) +
          eLpNorm (fun q => X.datum.slab.length q (Canonical.alpha X.phase q θ)) d
            (X.faceMeasure v θ) +
          eLpNorm (fun q => X.datum.slab.length q (Canonical.logGrad X.datum.slab q)) d
            (X.faceMeasure v θ) +
          eLpNorm (fun q => (X.phase.jet q θ).d) d (X.faceMeasure v θ) ≤
        ENNReal.ofReal (c₀ * η)) ∧
      ∀ r : ℕ, ∀ m ∈ Icc (-3:ℤ) 3,
        eLpNorm (fun q => X.b q θ ^ m *
          NormalSlab.diff (E := Space) X.time (fun q => X.f r q θ) q (X.L q θ)) 3
            (X.faceMeasure v θ) ≤ ENNReal.ofReal (c₀ * X.e r) := by
  obtain ⟨c₁,hc₁,H⟩ := FIO.Face.source_derivative C κ.one_le_Kf (K₀ := max κ.Ktr κ.K₁)
    (κ.one_le_Ktr.trans (le_max_left _ _))
  refine ⟨8 * c₁ + 1,by linarith,fun {S η X Xo Yo lo hi} h θ v => ?_⟩
  have hη : 0 < η := X.size.1
  obtain ⟨h₁,h₂⟩ := H h.face MeasurableSet.univ fun θ _ => h.angle_bounds θ
  have hs := FIO.Face.prefix_ae (X := X) v θ
  refine ⟨fun d hd => ?_,fun r m hm => ?_⟩
  · have h₃ := (h₂ θ (mem_univ θ) v).2 d hd
    have h₄ : eLpNorm (fun q => (X.phase.jet q θ).d) d (X.faceMeasure v θ) =
        eLpNorm (ordinaryLength X.phase θ .d) d (X.faceMeasure v θ) := by
      refine eLpNorm_congr_norm_ae (hs.mono fun q hq => ?_)
      have h₅ : ordinaryLength X.phase θ .d q = |(X.phase.jet q θ).d| :=
        (X.charted.ordinary_d hq θ).trans (X.charted.size_d hq θ)
      rw [h₅,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]
    rw [h₄,eLpNorm_congr_ae (hs.mono fun q hq => (X.theta_length hq θ).1)]
    refine h₃.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hη.le))
    linarith
  · obtain ⟨Bf,-,-,-,h₃⟩ := h₁ r
    have h₄ := h₃ θ (mem_univ θ) v 0 (mem_insert _ _)
    have h₅ : eLpNorm (fun q => prefixSource X r 0 q θ) 3 (X.faceMeasure v θ) ≤
        ENNReal.ofReal (c₁ * X.e r) :=
      ((le_add_left le_rfl).trans (le_add_right le_rfl)).trans h₄
    have h₆ : eLpNorm (fun q => X.b q θ ^ m *
        NormalSlab.diff (E := Space) X.time (fun q => X.f r q θ) q (X.L q θ)) 3
          (X.faceMeasure v θ) ≤ ENNReal.ofReal 8 *
        eLpNorm (fun q => prefixSource X r 0 q θ) 3 (X.faceMeasure v θ) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hs.mono fun q hq => ?_) 3
      obtain ⟨h₇,h₈⟩ := X.charted.lapse_power hq θ hm
      rw [prefixSource,zero_mul,add_zero,norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (Real.norm_of_nonneg h₇.le).trans_le h₈
    refine h₆.trans ((mul_le_mul_right h₅ _).trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [X.e_pos r]

end ProductField
end Curvature.Aggregation
