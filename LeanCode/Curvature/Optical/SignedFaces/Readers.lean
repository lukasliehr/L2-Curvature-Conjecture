import Curvature.Optical.FixedFace.Traces.Magnitudes
import Curvature.Optical.SignedFaces.Inside
import Curvature.Optical.SignedFaces.Traces

/-!
# The optical fields of a signed face in a transported chart

Let `Φ` be a transported chart of a face of `st:fd149-2:faces`. The fields of the normalized face
given by `Φ` are the pullbacks of the closed fields of the signed face. In particular all lengths
on the face, caps included, are values of continuous functions on the closed product. They do not
depend on the chart.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.SignedFaces

open Angular (Space Sphere planeAt)
open ClosedData (times includeInterior)
open FixedFace.Traces (openStrip openStrip_open openStrip_sub strip_unique closed_eqOn eqOn_strip
  sectionMetric)
open Heat.Plane (X)
open Lapse (UniformProduct)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open RaySup (strip)
open Strategy (Sign)
open Tensor (oneFormEquiv)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "A₀" => 𝓘(ℝ,Event)
local notation "𝓒" => 𝓘(ℝ,ℝ × X)

variable {S Λ : ℝ} {D : UniformProduct S Λ}

namespace FaceChart

variable {W : SignedFaces D} {σ : Sign} {θ : Sphere} {v K : ℝ} (C : FaceChart W σ θ v K)
    {z : ℝ × X}

/-- The label vectors of the chart at a face point. -/
def E (z : ℝ × X) : X →L[ℝ] TangentSpace A (C.Φ z) :=
  (mfderivWithin 𝓒 A C.Φ (strip S) z).comp (ContinuousLinearMap.inr ℝ ℝ X)

theorem E_time (hz : z ∈ strip S) (w : X) :
    mvfderiv A (cutClock D.times) (C.Φ z) (C.E z w) = 0 := by
  have hd : UniqueDiffWithinAt ℝ (ShortNull.Strip 0 S) z := strip_unique D.length z hz
  have he : EqOn (cutClock D.times ∘ C.Φ) Prod.fst (ShortNull.Strip 0 S) :=
    fun y hy => C.over_time y hy
  have hh := mfderiv_comp_mfderivWithin z (cut_clock.mdifferentiable _)
    ((C.smooth z hz).mdifferentiableWithinAt (by simp)) hd.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,fderivWithin_congr he (he hz),fderivWithin_fst hd] at hh
  exact (DFunLike.congr_fun hh ((0,w) : ℝ × X)).symm

theorem E_pair (hz : z ∈ strip S) (w w' : X) :
    D.field (C.Φ z) (C.E z w) (C.E z w') = sectionMetric D.base C.x z w w' :=
  (C.section_metric hz w w').symm

/-- An orthonormal basis of the section metric gives an orthonormal basis of the screen. -/
theorem frame (hz : z ∈ strip S) {b : Fin 2 → X}
    (hb : ∀ i j, sectionMetric D.base C.x z (b i) (b j) = if i = j then 1 else 0) :
    W.Frame σ θ (C.Φ z) fun i => C.E z (b i) where
  ortho i j := (C.E_pair hz _ _).trans (hb i j)
  time _ := C.E_time hz _
  level _ := C.tangent hz _

/-- A function of a point and two tangent vectors depends on the coordinates of the vectors only. -/
theorem field_transport {R : Type*}
    (F : ∀ p : D.times × Space, TangentSpace A p → TangentSpace A p → R) {p q : D.times × Space}
    (h : p = q) {x x' : TangentSpace A p} {y y' : TangentSpace A q}
    (hx : (dι p x : Event) = dι q y) (hx' : (dι p x' : Event) = dι q y') : F p x x' = F q y y' := by
  subst h
  rw [(incl_invertible p).injective hx,(incl_invertible p).injective hx']

/-- Fields along the open face are values of the closed fields on the label vectors. -/
theorem inner_value {R : Type*}
    (F : ∀ p : D.times × Space, TangentSpace A p → TangentSpace A p → R) (hz : z ∈ openStrip S)
    (w w' : X) : F (D.inner (C.open_ D.length z))
      (D.push _ (mfderiv 𝓒 A₀ (C.open_ D.length) z ((0,w) : ℝ × X)))
      (D.push _ (mfderiv 𝓒 A₀ (C.open_ D.length) z ((0,w') : ℝ × X))) =
        F (C.Φ z) (C.E z w) (C.E z w') :=
  field_transport F (C.open_inner D.length hz)
    ((D.push_deriv _ _).trans (C.open_deriv D.length hz (0,w)))
    ((D.push_deriv _ _).trans (C.open_deriv D.length hz (0,w')))

variable {K' : ℝ} (hK : K ≤ K') (h₂ : 2 ≤ K')

theorem read_eq {u : times 0 S × Space → ℝ} {w : D.times × Space → ℝ}
    (h : ∀ p, u p = w (D.inner p)) (hw : Continuous w) :
    EqOn ((C.traces hK h₂).read u) (fun z => w (C.Φ z)) (strip S) :=
  closed_eqOn D.length (hw.comp_continuousOn C.smooth.continuousOn) fun _ hz =>
    (h _).trans (congrArg w (C.open_inner D.length hz))

/-- The pullback of a covector field in the open face. -/
theorem pull_one {F : Tensor.Field Event (times 0 S × Space) 0 1}
    {ℓ : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] ℝ}
    (h : ∀ (p : times 0 S × Space) (x : ((W.optical σ θ).screen.fibre p).plane),
      oneFormEquiv _ (F p) x.val = ℓ (D.inner p) (D.push p x)) (hz : z ∈ openStrip S) (w : X) :
    (C.traces hK h₂).pull₁ F z w = ℓ (C.Φ z) (C.E z w) :=
  (h _ ⟨_,(C.traces hK h₂).interior.mem hz _⟩).trans
    (C.inner_value (fun p x _ => ℓ p x) hz _ 0)

/-- The pullback of a bilinear field in the open face. -/
theorem pull_two {F : Tensor.Field Event (times 0 S × Space) 0 2}
    {β : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ}
    (h : ∀ (p : times 0 S × Space) (x y : ((W.optical σ θ).screen.fibre p).plane),
      letI := tangent_finite A₀ p
      bilinear (F p) x y = β (D.inner p) (D.push p x) (D.push p y)) (hz : z ∈ openStrip S)
    (w w' : X) : (C.traces hK h₂).pull₂ F z w w' = β (C.Φ z) (C.E z w) (C.E z w') :=
  (h _ ⟨_,(C.traces hK h₂).interior.mem hz _⟩ ⟨_,(C.traces hK h₂).interior.mem hz _⟩).trans
    (C.inner_value (fun p x y => β p x y) hz _ _)

theorem length_two {B : ℝ × X → Chart.Form X}
    {β : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B (strip S))
    (hi : ∀ z ∈ openStrip S, ∀ w w', B z w w' = β (C.Φ z) (C.E z w) (C.E z w'))
    (hβ : ∀ Y Z, SmoothField A Y → SmoothField A Z → SmoothScalar A fun p => β p (Y p) (Z p)) :
    EqOn ((C.traces hK h₂).plane.length (FixedFace.bilinear B))
      (fun z => W.size₂ σ θ (C.Φ z) (β (C.Φ z))) (strip S) := by
  let H := C.traces hK h₂
  refine fun _ hz => eqOn_strip D.length
    (H.plane.length_continuous (FixedFace.bilinear_smooth hB))
    ((size₂_continuous hβ).comp_continuousOn C.smooth.continuousOn) (fun z hz => ?_) hz
  have hz' := openStrip_sub hz
  obtain ⟨b,hb⟩ := H.ortho hz'
  refine (Real.sqrt_sq (H.length_nonneg _ _)).symm.trans ?_
  rw [H.length_two _ hz' hb]
  exact Eq.trans (congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (hi z hz _ _)))
      (size₂_frame (C.frame hz' hb) _).symm

theorem length_one {a : ℝ × X → X →L[ℝ] ℝ} {ℓ : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] ℝ}
    (ha : ContDiffOn ℝ ∞ a (strip S))
    (hi : ∀ z ∈ openStrip S, ∀ w, a z w = ℓ (C.Φ z) (C.E z w))
    (hℓ : ∀ Y, SmoothField A Y → SmoothScalar A fun p => ℓ p (Y p)) :
    EqOn ((C.traces hK h₂).plane.length (FixedFace.covector a))
      (fun z => W.size₁ σ θ (C.Φ z) (ℓ (C.Φ z))) (strip S) := by
  let H := C.traces hK h₂
  refine fun _ hz => eqOn_strip D.length
    (H.plane.length_continuous (FixedFace.covector_smooth ha))
    ((size₁_continuous hℓ).comp_continuousOn C.smooth.continuousOn) (fun z hz => ?_) hz
  have hz' := openStrip_sub hz
  obtain ⟨b,hb⟩ := H.ortho hz'
  refine (Real.sqrt_sq (H.length_nonneg _ _)).symm.trans ?_
  rw [H.length_one _ hz' hb]
  exact Eq.trans (congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (hi z hz _))) (size₁_frame (C.frame hz' hb) _).symm

end FaceChart

/-- Every point of the closed product has an orthonormal screen basis. -/
theorem exists_frame (W : SignedFaces D) (σ : Sign) (θ : Sphere) (p : D.times × Space) :
    ∃ f, W.Frame σ θ p f := by
  let e := (stdOrthonormalBasis ℝ (planeAt θ)).reindex (finCongr (Angular.planeAt_finrank θ))
  let C := FaceChart.angular W σ θ e (W.U σ (p,θ))
  have hp : p ∈ W.face σ θ (W.U σ (p,θ)) := rfl
  rw [← C.image] at hp
  obtain ⟨z,hz,he⟩ := hp
  obtain ⟨b,hb⟩ := (C.traces le_rfl (by norm_num)).ortho hz
  have h : ∃ f, W.Frame σ θ (C.Φ z) f := ⟨_,C.frame hz hb⟩
  rwa [he] at h

/-! ### The lists of the ordinary incoming estimate -/

/-- The lengths of `χ, ζ, k_P, κ, κ̄, d, ν` at a point of the closed product. -/
def ordinarySize (W : SignedFaces D) (σ : Sign) (θ : Sphere) : Fin 7 → D.times × Space → ℝ
  | 0 => fun p => W.size₂ σ θ p (W.chi σ θ p)
  | 1 => fun p => W.size₁ σ θ p (W.zeta σ θ p)
  | 2 => fun p => W.size₂ σ θ p (D.second p)
  | 3 => fun p => W.size₁ σ θ p (W.kappa σ θ p)
  | 4 => fun p => W.size₁ σ θ p (W.kappaBar σ θ p)
  | 5 => fun p => |W.d σ θ p|
  | 6 => fun p => |W.nu σ θ p|

/-- `Bb`, the length of `d_P b`, `Lb`, the slice lengths of `k` and `a`, and the lengths of
`θ` and `κ - ζ` at a point of the closed product. -/
def furtherSize (W : SignedFaces D) (σ : Sign) (θ : Sphere) : Fin 7 → D.times × Space → ℝ
  | 0 => fun p => mvfderiv A (W.b σ θ) p (W.B σ θ p)
  | 1 => fun p => W.size₁ σ θ p (mvfderiv A (W.b σ θ) p)
  | 2 => fun p => mvfderiv A (W.b σ θ) p (W.L σ θ p)
  | 3 => D.secondSize
  | 4 => D.accelSize
  | 5 => fun p => W.size₂ σ θ p (W.bend σ θ p)
  | 6 => fun p => W.size₁ σ θ p (W.kappa σ θ p - W.zeta σ θ p)

namespace FaceChart

variable {W : SignedFaces D} {σ : Sign} {θ : Sphere} {v K K' : ℝ} (C : FaceChart W σ θ v K)
    (hK : K ≤ K') (h₂ : 2 ≤ K')

theorem read_b : EqOn ((C.traces hK h₂).read (W.optical σ θ).b) (fun z => W.b σ θ (C.Φ z))
    (strip S) :=
  C.read_eq hK h₂ (W.optical_b σ θ) (Coarea.scalar_contMDiff (W.smooth_b σ θ)).continuous

theorem read_qb : EqOn ((C.traces hK h₂).read (W.optical σ θ).qb) (fun z => W.qb σ θ (C.Φ z))
    (strip S) :=
  C.read_eq hK h₂ (W.inner_qb σ θ) (Coarea.scalar_contMDiff (W.smooth_qb σ θ)).continuous

theorem read_Bb : EqOn ((C.traces hK h₂).read (act (W.optical σ θ).B (W.optical σ θ).b))
    (fun z => mvfderiv A (W.b σ θ) (C.Φ z) (W.B σ θ (C.Φ z))) (strip S) :=
  C.read_eq hK h₂ (W.inner_Bb σ θ)
    (Coarea.scalar_contMDiff (W.smooth_db σ θ (W.smooth_B σ θ))).continuous

theorem length_kappa : EqOn ((C.traces hK h₂).plane.length
    (FixedFace.covector ((C.traces hK h₂).read₁ (W.optical σ θ).kappa)))
      (fun z => W.size₁ σ θ (C.Φ z) (W.kappa σ θ (C.Φ z))) (strip S) :=
  C.length_one hK h₂ (C.traces hK h₂).kappa_smooth (fun _ hz w =>
    (DFunLike.congr_fun ((C.traces hK h₂).kappa_inner hz) w).trans
      (C.pull_one hK h₂ (fun _ x => W.inner_kappa σ θ x) hz w)) fun _ => W.smooth_kappa σ θ

theorem length_kP : EqOn ((C.traces hK h₂).plane.length
    (FixedFace.bilinear ((C.traces hK h₂).read₂ (W.optical σ θ).kP)))
      (fun z => W.size₂ σ θ (C.Φ z) (D.second (C.Φ z))) (strip S) :=
  C.length_two hK h₂ (C.traces hK h₂).kP_smooth (fun _ hz w w' =>
    (DFunLike.congr_fun (DFunLike.congr_fun ((C.traces hK h₂).kP_inner hz) w) w').trans
      (C.pull_two hK h₂ (fun _ x y => W.inner_kP σ θ x y) hz w w')) fun _ _ => D.smooth_second

/-- **The seven ordinary fields.** Their lengths on the face are the closed lengths. -/
theorem ordinary_length : ∀ i, EqOn ((C.traces hK h₂).plane.length ((C.traces hK h₂).ordinary i).2)
    (fun z => W.ordinarySize σ θ i (C.Φ z)) (strip S)
  | 0 => C.length_two hK h₂ (C.traces hK h₂).chi_smooth (fun _ hz w w' =>
      (DFunLike.congr_fun (DFunLike.congr_fun ((C.traces hK h₂).chi_inner hz) w) w').trans
        (C.pull_two hK h₂ (fun _ x y => W.inner_chi σ θ x y) hz w w'))
      fun _ _ => W.smooth_chi σ θ
  | 1 => C.length_one hK h₂ (C.traces hK h₂).zeta_smooth (fun _ hz w =>
      (DFunLike.congr_fun ((C.traces hK h₂).zeta_inner hz) w).trans
        (C.pull_one hK h₂ (fun _ x => W.inner_zeta σ θ x) hz w)) fun _ => W.smooth_zeta σ θ
  | 2 => C.length_kP hK h₂
  | 3 => C.length_kappa hK h₂
  | 4 => C.length_one hK h₂ (C.traces hK h₂).kappaBar_smooth (fun _ hz w =>
      (DFunLike.congr_fun ((C.traces hK h₂).kappaBar_inner hz) w).trans
        (C.pull_one hK h₂ (fun _ x => W.inner_kappaBar σ θ x) hz w))
      fun _ => W.smooth_kappaBar σ θ
  | 5 => fun _ hz => ((C.traces hK h₂).length_zero _ hz).trans (congrArg abs
      (C.read_eq hK h₂ (W.inner_d σ θ) (Coarea.scalar_contMDiff (W.smooth_d σ θ)).continuous hz))
  | 6 => fun _ hz => ((C.traces hK h₂).length_zero _ hz).trans (congrArg abs
      (C.read_eq hK h₂ (W.inner_nu σ θ) (Coarea.scalar_contMDiff (W.smooth_nu σ θ)).continuous hz))

private theorem further_db : EqOn ((C.traces hK h₂).further 1)
    (fun z => W.furtherSize σ θ 1 (C.Φ z)) (strip S) := by
  let H := C.traces hK h₂
  refine C.length_one hK h₂ ((H.b_smooth.smul (H.zeta_smooth.sub H.kappa_smooth)).congr H.dPb_eq)
    (fun z hz w => ?_) fun _ => W.smooth_db σ θ
  have h : H.read₁ (H.optical.screen.dP H.optical.b) z =
      H.pull₁ (H.optical.screen.dP H.optical.b) z := by
    refine (H.dPb_eq (openStrip_sub hz)).trans ?_
    change H.read H.optical.b z • (H.read₁ H.optical.zeta z - H.read₁ H.optical.kappa z) = _
    rw [H.zeta_inner hz,H.kappa_inner hz,H.b_inner hz]
    ext v
    rw [H.pull₁_apply,H.optical.dP_b (H.pt_mem hz),map_smul,map_sub]
    rfl
  exact (DFunLike.congr_fun h w).trans (C.pull_one hK h₂ (fun _ x => W.inner_dP σ θ x) hz w)

private theorem further_k : EqOn ((C.traces hK h₂).further 3)
    (fun z => W.furtherSize σ θ 3 (C.Φ z)) (strip S) := fun z hz => by
  obtain ⟨f,hf⟩ := W.exists_frame σ θ (C.Φ z)
  refine ((C.traces hK h₂).kSize_eq hz).trans ?_
  have h := C.read_eq hK h₂ (W.inner_delta σ θ)
    (Coarea.scalar_contMDiff (W.smooth_kappa σ θ (W.smooth_V σ θ))).continuous hz
  exact (congrArg Real.sqrt (Eq.trans (congrArg₂ (· + ·) (congrArg₂ (fun x y => x ^ 2 + 2 * y ^ 2)
    (C.length_kP hK h₂ hz) (C.length_kappa hK h₂ hz)) (congrArg (· ^ 2) h))
      (second_split hf).symm)).trans (Real.sqrt_sq (Real.sqrt_nonneg _))

private theorem further_a : EqOn ((C.traces hK h₂).further 4)
    (fun z => W.furtherSize σ θ 4 (C.Φ z)) (strip S) := fun z hz => by
  let H := C.traces hK h₂
  obtain ⟨f,hf⟩ := W.exists_frame σ θ (C.Φ z)
  refine (H.aSize_eq hz).trans ?_
  have h := C.read_eq hK h₂ (W.inner_q σ θ)
    (Coarea.scalar_contMDiff (D.smooth_accel (W.smooth_V σ θ))).continuous hz
  have h₁ := C.length_one hK h₂ (ℓ := D.accel) (H.kappa_smooth.sub H.kappaBar_smooth)
    (fun z hz w => by
      rw [sub_apply,H.kappa_inner hz,H.kappaBar_inner hz]
      refine (congrArg₂ (· - ·) (C.pull_one hK h₂ (fun _ x => W.inner_kappa σ θ x) hz w)
        (C.pull_one hK h₂ (fun _ x => W.inner_kappaBar σ θ x) hz w)).trans ?_
      exact sub_sub_cancel _ _) (fun _ => D.smooth_accel) hz
  exact (congrArg Real.sqrt (Eq.trans (congrArg₂ (· + ·) (congrArg (· ^ 2) h₁)
    (congrArg (· ^ 2) h)) (accel_split hf).symm)).trans (Real.sqrt_sq (Real.sqrt_nonneg _))

private theorem further_Lb : EqOn ((C.traces hK h₂).further 2)
    (fun z => W.furtherSize σ θ 2 (C.Φ z)) (strip S) :=
  C.read_eq hK h₂ (W.inner_Lb σ θ)
    (Coarea.scalar_contMDiff (W.smooth_db σ θ (W.smooth_L σ θ))).continuous

private theorem further_bend : EqOn ((C.traces hK h₂).further 5)
    (fun z => W.furtherSize σ θ 5 (C.Φ z)) (strip S) := by
  let H := C.traces hK h₂
  refine C.length_two hK h₂ (β := W.bend σ θ) (H.chi_smooth.add H.kP_smooth)
    (fun z hz w w' => ?_) fun _ _ => W.smooth_bend σ θ
  rw [bend_eq]
  exact congrArg₂ (· + ·)
    ((DFunLike.congr_fun (DFunLike.congr_fun (H.chi_inner hz) w) w').trans
      (C.pull_two hK h₂ (fun _ x y => W.inner_chi σ θ x y) hz w w'))
    ((DFunLike.congr_fun (DFunLike.congr_fun (H.kP_inner hz) w) w').trans
      (C.pull_two hK h₂ (fun _ x y => W.inner_kP σ θ x y) hz w w'))

private theorem further_zeta : EqOn ((C.traces hK h₂).further 6)
    (fun z => W.furtherSize σ θ 6 (C.Φ z)) (strip S) := fun z hz => by
  let H := C.traces hK h₂
  refine (H.vSize_eq hz).trans ?_
  refine C.length_one hK h₂ (ℓ := fun p => W.kappa σ θ p - W.zeta σ θ p)
    (H.kappa_smooth.sub H.zeta_smooth) (fun z hz w => ?_)
    (fun _ hY => (W.smooth_kappa σ θ hY).sub (W.smooth_zeta σ θ hY)) hz
  exact congrArg₂ (· - ·) ((DFunLike.congr_fun (H.kappa_inner hz) w).trans
      (C.pull_one hK h₂ (fun _ x => W.inner_kappa σ θ x) hz w))
    ((DFunLike.congr_fun (H.zeta_inner hz) w).trans
      (C.pull_one hK h₂ (fun _ x => W.inner_zeta σ θ x) hz w))

/-- **The further magnitudes.** Their values on the face are the closed values. -/
theorem further_value : ∀ i, EqOn ((C.traces hK h₂).further i)
    (fun z => W.furtherSize σ θ i (C.Φ z)) (strip S)
  | 0 => C.read_Bb hK h₂
  | 1 => C.further_db hK h₂
  | 2 => C.further_Lb hK h₂
  | 3 => C.further_k hK h₂
  | 4 => C.further_a hK h₂
  | 5 => C.further_bend hK h₂
  | 6 => C.further_zeta hK h₂

end FaceChart

end Curvature.Optical.SignedFaces
