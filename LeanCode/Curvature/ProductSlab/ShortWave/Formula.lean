import Curvature.ProductSlab.Atoms.Represented
import Curvature.ProductSlab.ShortWave.Frame

/-!
# The signed formula and the mixed norm of an entry

For Theorem `st:a25-short-atoms:wave`. The completed wave of an entry on a window is the path of the
entry, so the cap series is a formula for the four classical derivatives with one joint radial
representative. It holds in `L²(dV)` of the cylinders and with absolutely convergent integrals
almost everywhere, and its spatial part is the signed derivative data on the window. The paired
representation of the extension by births bounds `dφ` in `L²(I;L⁷)` by the budget.
-/

open Filter MeasureTheory Module Set Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms.Radial (product transform)
open FixedPhase (atomConstant birthMeasure capBirth capBirth_measurable capBirth_mem capLabels
  capSign capSign_measurable exists_frame legField path_first path_second radial_integral
  windowMask)
open Fourier.ProductL2 (slice)
open Impulse (ShortChart ShortData shrink windowIn windowLeft)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Restart.Completed (Graph HomOne leafVolume)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {Λ K ε M η N : ℝ}

/-- The formula for the derivatives `e₀φ`, …, `e₃φ` over I with one joint representative G of the
radial transforms of the signed coefficients. The branches are Bochner integrable on the labels and
angles in `L²(dV)` of every cylinder `[0,S] × {|x_i| ≤ L}` and their integral is the derivative cut
to I. At almost every point over I the scalar integrals converge absolutely. -/
structure BranchFormula (h : ShortChart D Λ K ε M η N) (I : Window S)
    (φ : D.full.J × Space → ℝ) (G : (capLabels I).Γ × (Sphere × ℝ) → ℂ) : Prop where
  bulk : ∀ (L : ℝ) (μ : Fin 4),
    let V := h.slab.product.volumeOn (Impulse.cylinder S L)
    let B := h.slab.product.cutKernel μ (capBirth I) I.b (capSign I) G
    (∀ᵐ w ∂(capLabels I).ν.prod Angular.σ, MemLp (fun p => B (w,p)) 2 V) ∧
    Integrable (slice V B) ((capLabels I).ν.prod Angular.σ) ∧
    ⇑(∫ w, slice V B w ∂(capLabels I).ν.prod Angular.σ) =ᵐ[V]
      fun p => windowMask I.a I.b p.1 * h.slab.product.legD μ (lift φ) p
  pointwise : ∀ᵐ q ∂(D.vol D.full).restrict {q | q.1.val ∈ Icc I.a I.b}, ∀ μ : Fin 4,
    Integrable (D.branch I G μ q) ((capLabels I).ν.prod Angular.σ) ∧
    (Connection.D A ((D.setting D.full).e μ) φ q : ℂ) =
      ∫ γ, ∫ θ, D.branch I G μ q (γ,θ) ∂Angular.σ ∂(capLabels I).ν

section Mixed

variable (h : ShortChart D Λ K ε M η N)

/-- A mixed norm over a window in terms of a field on the slab of the prefix. -/
theorem mixed_window {E : Type*} [NormedAddCommGroup E] (I : Window S) {f : I.J × Space → ℝ}
    {g : Point 3 → E} (he : ∀ᵐ r : I.J ∂I.dt, ∀ᵐ x ∂h.slab.product.μ r.val,
      ‖f (r,x)‖ = ‖g (r.val,x)‖) (p q : ℝ≥0∞) :
    D.mixed I p q f ≤ h.slab.product.mixed p q g := by
  have hμ (r : I.J) : D.μ (D.time I r) = h.slab.product.μ r.val := by
    rw [← D.volume_form I r,← D.leaf_eq I r]
    exact congrArg leafVolume (funext fun x => (h.slab_leaf (r.val,x)).symm)
  have h₁ : D.norm I q f =ᵐ[I.dt] h.slab.product.sliceNorm q g ∘ Subtype.val := by
    filter_upwards [he] with r hr
    rw [Framed.norm,hμ]
    exact eLpNorm_congr_norm_ae hr
  have h₂ : I.dt.map Subtype.val = volume.restrict (Icc I.a I.b) :=
    map_comap_subtype_coe measurableSet_Icc volume
  have h₃ := (MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := I.a) (b := I.b))
    ).eLpNorm_map_measure (g := h.slab.product.sliceNorm q g) (p := p) (μ := I.dt)
  refine (eLpNorm_congr_ae h₁).trans_le (h₃.symm.trans_le ((congrArg (fun μ =>
    eLpNorm (h.slab.product.sliceNorm q g) p μ) h₂).trans_le ?_))
  exact eLpNorm_mono_measure _ (Measure.restrict_mono I.sub le_rfl)

end Mixed

namespace Entry

variable {h : ShortChart D Λ K ε M η N} {C_S Kb : ℝ} {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] {P : ShortData h C_S Kb X}
  {φ : D.full.J × Space → ℝ} {y : C(Icc 0 S, Graph (chartWeight η))} {F : HomForcing 0 S}
  (H : Entry D.toFramed φ y F) {I : Window S} {g : ℝ → HomOne} (hg : StronglyMeasurable g)
  (he : g =ᵐ[stripTime I.a I.b]
    P.corrected I (y (windowIn I (windowLeft I)),shrink I.sub F))
include H he

/-- The extension of the completed wave agrees with the path of the entry on the window. -/
theorem extension_eq : (P.extension I (y (windowIn I (windowLeft I))) g).comp (windowIn I) =
    y.comp (windowIn I) := (P.extension_window _ _ he).trans (H.solution I P).symm

include hg

/-- The four derivatives of an entry over a window as absolutely convergent signed integrals. -/
theorem formula {G : (capLabels I).Γ × (Sphere × ℝ) → ℂ} (hG : Measurable G)
    (hr : ∀ᵐ γ ∂(capLabels I).ν, transform (P.signed I (y (windowIn I (windowLeft I))) g γ)
      =ᵐ[product] fun x => G (γ,x)) : BranchFormula h I φ G := by
  have hC := P.capSeries _ _ hg he
  have hE := H.extension_eq he
  have hi (L : ℝ) (j : Fin 4) :
      let V := h.slab.product.volumeOn (Impulse.cylinder S L)
      let B := h.slab.product.cutKernel j (capBirth I) I.b (capSign I) G
      (∀ᵐ w ∂(capLabels I).ν.prod Angular.σ, MemLp (fun p => B (w,p)) 2 V) ∧
      (∀ᵐ p ∂V, Integrable (fun w => B (w,p)) ((capLabels I).ν.prod Angular.σ)) ∧
      ⇑(∫ w, slice V B w ∂(capLabels I).ν.prod Angular.σ) =ᵐ[V]
        fun p => ∫ γ, ∫ θ, B ((γ,θ),p) ∂Angular.σ ∂(capLabels I).ν := by
    have H₀ : h.slab.product.Eikonal := h.slab.product_regular.eikonal h.slab.lt
    obtain ⟨C,hC'⟩ := H₀.exists_cap_bound L
    have k := radial_integral H₀ L (fun j ε f => (hC'.2 j ε f).2) (capBirth_measurable I)
      (capSign_measurable I) hC.integrable I.b j hG hr
    exact ⟨k.2.1,k.2.2.2.2.2.1.1,k.2.2.2.2.2.1.2⟩
  have hb (L : ℝ) (j : Fin 4) : ⇑(∫ w, slice (h.slab.product.volumeOn (Impulse.cylinder S L))
      (h.slab.product.cutKernel j (capBirth I) I.b (capSign I) G) w
        ∂(capLabels I).ν.prod Angular.σ) =ᵐ[h.slab.product.volumeOn (Impulse.cylinder S L)]
      fun p => windowMask I.a I.b p.1 * h.slab.product.legD j (lift φ) p := by
    rw [(hC.derivative L j hG hr).2.1]
    exact H.window_class h I hE L j
  refine ⟨fun L j => ⟨(hi L j).1,(hC.derivative L j hG hr).1,hb L j⟩,?_⟩
  have hv : ∀ᵐ p ∂h.slab.product.vol, ∀ j : Fin 4,
      Integrable (fun w => h.slab.product.cutKernel j (capBirth I) I.b (capSign I) G (w,p))
        ((capLabels I).ν.prod Angular.σ) ∧
      windowMask I.a I.b p.1 * h.slab.product.legD j (lift φ) p =
        ∫ γ, ∫ θ, h.slab.product.cutKernel j (capBirth I) I.b (capSign I) G ((γ,θ),p)
          ∂Angular.σ ∂(capLabels I).ν := by
    refine h.slab.product.ae_vol fun n => ae_all_iff.mpr fun j => ?_
    filter_upwards [(hi n j).2.1,(hi n j).2.2,hb n j] with p h₁ h₂ h₃
    exact ⟨h₁,h₃.symm.trans h₂⟩
  have hm : MeasurableSet {q : D.full.J × Space | q.1.val ∈ Icc I.a I.b} :=
    (measurable_subtype_coe.comp measurable_fst) measurableSet_Icc
  filter_upwards [ae_restrict_of_ae (h.slab_volume.quasiMeasurePreserving.ae hv),
    ae_restrict_mem hm] with q hq hI j
  obtain ⟨h₁,h₂⟩ := hq j
  have hk (w) := kernel_branch h I G j q w
  have h₃ : windowMask I.a I.b q.1.val = 1 := if_pos hI
  have h₄ : windowMask I.a I.b q.1.val * h.slab.product.legD j (lift φ) (incl q) =
      (Connection.D A ((D.setting D.full).e j) φ q : ℂ) := by
    rw [h₃,one_mul,slab_legs h H.smooth]
  simp only [hk] at h₁ h₂
  exact ⟨h₁,h₄.symm.trans h₂⟩

/-- The signed derivative data of an entry on the window, with the labels
`{±1} ⊔ ({±1} × I)`, the births a and s and the coefficients `λ⁻¹(h_in)_σ` and `λ⁻¹(h_s)_σ`. -/
def signedData : Recovery.SignedData h.signedPhases (D.vol D.full)
    (fun i q => (D.setting D.full).e i.succ q) (Icc 0 S) (Icc I.a I.b) φ :=
  have hC := P.capSeries _ _ hg he
  have hr := Recovery.SignedData.exists_representative hC.measurable
  { smooth := H.smooth
    labels := capLabels I
    sign := capSign I
    birth := capBirth I
    measurable_sign := capSign_measurable I
    measurable_birth := capBirth_measurable I
    birth_mem := fun γ => I.sub (capBirth_mem I γ)
    f := P.signed I (y (windowIn I (windowLeft I))) g
    strong := hC.measurable
    finite := hC.integrable.2
    G := hr.choose
    measurable_G := hr.choose_spec.1
    represents := hr.choose_spec.2
    identity := by
      have hm : MeasurableSet {q : D.full.J × Space | q.1.val ∈ Icc I.a I.b} :=
        (measurable_subtype_coe.comp measurable_fst) measurableSet_Icc
      have k := H.formula hg he hr.choose_spec.1 (hr.choose_spec.2.mono fun γ h => h.symm)
      filter_upwards [k.pointwise,ae_restrict_mem hm] with q hq hI i
      obtain ⟨h₁,h₂⟩ := hq i.succ
      rw [← integrand_branch h I _ i hI.2] at h₁
      have h₃ := h₂.trans (integral_prod _ (hq i.succ).1).symm
      rw [← integrand_branch h I _ i hI.2] at h₃
      exact ⟨h₁,h₃⟩ }

/-- The signed data have the labels and the budget of the cap series. -/
theorem signedData_fields : (H.signedData hg he).labels = capLabels I ∧
    (H.signedData hg he).budget = P.signedBudget I (y (windowIn I (windowLeft I))) g := ⟨rfl,rfl⟩

/-- The bound `‖dφ‖_{L²(I;L⁷)} ≤ C_{K_band}P`. -/
theorem mixed_le : D.mixed I 2 7 (gradLen (D.setting I) (D.over I φ)) ≤
    ENNReal.ofReal (atomConstant Kb * P.signedBudget I (y (windowIn I (windowLeft I))) g) := by
  have hC := P.capSeries _ _ hg he
  have hR := hC.representation
  have hb := FixedPhase.AtomData.births_mixed (D := P.atoms) hR.integrable
  rw [hC.paired_budget.2] at hb
  refine le_trans (mixed_window h I ?_ 2 7) hb
  set E := P.extension I (y (windowIn I (windowLeft I))) g
  have hs (i : Fin 3) : ∀ᵐ p ∂h.slab.product.vol, p.1 ∈ Icc I.a I.b →
      P.atoms.birthFirst (P.pairs I (y (windowIn I (windowLeft I))) g) i p =
        h.slab.product.legD i.succ (lift φ) p := by
    obtain ⟨v,hv⟩ := exists_frame (G := h.slab) (.first i) E
    obtain ⟨w,hw⟩ := exists_frame (G := h.slab) (.second i i) E
    have hu := (hR.unique i i (fun L => (memLp_congr_ae (hv L)).mpr (Lp.memLp _))
      (fun L => (memLp_congr_ae (hw L)).mpr (Lp.memLp _)) (path_first h.slab E i hv)
      (path_second h.slab E i i hw)).1
    refine h.slab.product.ae_vol fun n => ?_
    have hu' := (Measure.absolutelyContinuous_of_le (h.slab.product.volumeOn_mono
      (FixedPhase.cylinder_strip (S := S) n))).ae_le hu
    have hf := H.window_frame h I (H.extension_eq he) n i.succ
    rw [show legField i.succ = .first i from rfl] at hf
    filter_upwards [hu',hv n,hf] with p h₁ h₂ h₃ hp
    exact h₁.symm.trans (h₂.trans (h₃ hp))
  have hl := h.slab.product.ae_leaves (ae_all_iff.mpr hs)
  have hl' : ∀ᵐ t ∂stripTime I.a I.b, ∀ᵐ x ∂h.slab.product.μ t, ∀ i : Fin 3, t ∈ Icc I.a I.b →
      P.atoms.birthFirst (P.pairs I (y (windowIn I (windowLeft I))) g) i (t,x) =
        h.slab.product.legD i.succ (lift φ) (t,x) :=
    ae_mono (Measure.restrict_mono I.sub le_rfl) hl
  filter_upwards [ae_window I hl'] with r hr
  filter_upwards [hr] with x hx
  have hφ (i : Fin 3) : P.atoms.birthFirst (P.pairs I (y (windowIn I (windowLeft I))) g) i
      (r.val,x) = ((D.setting I).d (D.over I φ) (r,x) i : ℂ) := by
    refine (hx i r.2).trans ((slab_legs h H.smooth i.succ (⟨r.val,I.sub r.2⟩,x)).trans ?_)
    exact congrArg Complex.ofReal (congrFun (D.d_cut (V := I) (W := D.full) I.sub
      H.smooth.mdifferentiable (r,x)) i).symm
  refine (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans ?_
  rw [EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  change _ = ‖P.atoms.birthFirst (P.pairs I (y (windowIn I (windowLeft I))) g) i (r.val,x)‖ ^ 2
  rw [hφ i,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Entry

end Curvature.ProductSlab
