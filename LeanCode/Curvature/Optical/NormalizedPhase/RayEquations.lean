import Curvature.Optical.NormalizedPhase.Identify

/-!
# Angular differentiation of the ray equations

Lemma `st:fd119-1:ray-equations`. The laws of the optical one-jet give `D_LL = -dL` and
`L log b = -d` at every point and angle. Differentiate both in the angle by the commutation
rules of `AngularGeometry.LocalMetric`. All coefficients of the metric and of T are independent
of the angle, and the row `D_XL = χ(X,·)^♯ - κ(X)L` removes the derivative in the direction W.
The calculation applies unchanged at the points of the faces.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
open scoped RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space ChartPlane planeAt)
open NormalData (Event Family Model)
open AngularGeometry (Patch LocalMetric LocalOptics Jet dot)
open Dispersive (angularD velocity)
open Chart (Form Lin)

variable {τ m : ℝ} {I : Set ℝ}

namespace Product

variable (P : Product τ m I) (U : Family) (p : Event) (θ : Sphere)

/-- The derivative along the null generator L at a fixed angle. -/
def along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Event → F) : F :=
  fderivWithin ℝ f P.slab p (P.L U p θ)

/-- The vector of the screen which is γ-dual to the restriction of a covector. -/
def sharp (α : Lin Space ℝ) : Space := (P.h p).inverse (α.comp (P.proj U p θ))

/-- The vector field `W_v` on the product, as a spacetime vector. -/
def Wfield (v : planeAt θ) (q : Event) : Event := (0,P.W U q θ v)

end Product

namespace Phase

variable {P : Product τ m I} {U : Family} (h : Phase P U) {p : Event} (hp : p ∈ P.slab) (θ : Sphere)
include h hp

omit h in
theorem sharp_pair (α : Lin Space ℝ) (X : Space) :
    P.h p (P.sharp U p θ α) X = α (P.proj U p θ X) := by
  rw [Product.sharp,(P.h_invertible hp).self_apply_inverse]
  rfl

/-- The dual lies in the screen and represents α there. -/
theorem sharp_screen (α : Lin Space ℝ) : P.sharp U p θ α ∈ P.screen U p θ ∧
    ∀ X ∈ P.screen U p θ, P.h p (P.sharp U p θ α) X = α X := by
  refine ⟨?_,fun X hX => by rw [sharp_pair hp,Product.proj_screen hX]⟩
  rw [Product.mem_screen,P.h_symm hp,sharp_pair hp,h.proj_V hp,map_zero]

theorem jet_sharp {α : Lin Event ℝ} {β : Lin Space ℝ} (hα : ∀ X, α X = β X.2)
    (hβ : β (P.V U p θ) = 0) : (P.jet U p θ).sharp α = (0,P.sharp U p θ β) := by
  refine (h.laws θ hp).ext fun X => ?_
  rw [(h.laws θ hp).sharp_pair,hα]
  change _ = P.metric p _ X
  rw [P.metric_apply,sharp_pair hp,Product.proj_apply,map_sub,map_smul,hβ]
  simp

section Derivatives

variable (v : planeAt θ)

local notation "y₀" => extChartAt (𝓡 2) θ θ
local notation "ϑ" => velocity θ v
local notation "O" => optics h θ

omit h in
theorem mem_center : (p,y₀) ∈ (P.patch θ).R :=
  (P.mem_patch θ).mpr ⟨hp,mem_extChartAt_target θ⟩

/-- The angular derivative of V in the chart is `W_v`. -/
theorem dot_V : dot ϑ (fun q => P.V U q.1 (angle θ q.2)) (p,y₀) = P.W U p θ v :=
  P.dot_velocity (f := fun p ν => P.V U p ν) θ hp (h.smooth_V θ) v

theorem dot_N : dot ϑ (O).N (p,y₀) = P.Wfield U θ v p := by
  have hq := mem_center hp θ
  have h₁ := Patch.dot_map ϑ (ContinuousLinearMap.inr ℝ ℝ Space) (h.smooth_V θ) hq
  rw [h.dot_V hp θ v] at h₁
  exact (Patch.dot_congr ϑ (fun q hq => h.optics_N θ hq) hq).trans h₁

theorem dot_L : dot ϑ (O).L (p,y₀) = P.Wfield U θ v p := by
  have hs := Patch.dot_sub ϑ (LocalOptics.smooth_L (P := O)) (LocalOptics.smooth_Tq (P := O))
    (mem_center hp θ)
  rw [show dot ϑ (O).Tq (p,y₀) = 0 from Patch.dot_lift ϑ P.T _,sub_zero] at hs
  exact hs.symm.trans (h.dot_N hp θ v)

theorem dot_logb : dot ϑ (O).logb (p,y₀) = P.q U p θ v := by
  rw [Patch.dot_congr ϑ (fun q hq => h.optics_logb θ hq) (mem_center hp θ)]
  exact P.dot_velocity (f := fun p ν => Real.log (P.b U p ν)) θ hp (h.smooth_logb θ) v

theorem dot_u : dot ϑ (O).u (p,y₀) = -P.f U p θ v := by
  have hd := Patch.dot_neg ϑ (h.smooth_chart θ) (mem_center hp θ)
  rw [P.dot_velocity (f := fun p ν => U (p.1,p.2,ν)) θ hp (h.smooth_chart θ) v] at hd
  exact hd

omit h hp in
/-- A field at the central angle inherits smoothness from the chart. -/
theorem center_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Event × ChartPlane → F} (hf : (P.patch θ).Smooth f) :
    ContDiffOn ℝ ∞ (fun p => f (p,y₀)) P.slab := by
  have hc : ContDiff ℝ ∞ (fun p : Event => (p,y₀)) := contDiff_id.prodMk contDiff_const
  exact ContDiffOn.comp (s := P.slab) hf hc.contDiffOn fun p hp => mem_center hp θ

omit hp in
theorem smooth_W : ContDiffOn ℝ ∞ (fun p => P.W U p θ v) P.slab :=
  (center_smooth θ ((h.smooth_V θ).dot ϑ)).congr fun _ hp => (h.dot_V hp θ v).symm

omit hp in
theorem smooth_q : ContDiffOn ℝ ∞ (fun p => P.q U p θ v) P.slab :=
  (center_smooth θ ((LocalOptics.smooth_logb (P := O)).dot ϑ)).congr
    fun _ hp => (h.dot_logb hp θ v).symm

omit hp in
theorem smooth_f : ContDiffOn ℝ ∞ (fun p => P.f U p θ v) P.slab :=
  (center_smooth θ ((h.smooth_chart θ).dot ϑ)).congr fun _ hp =>
    (P.dot_velocity (f := fun p ν => U (p.1,p.2,ν)) θ hp (h.smooth_chart θ) v).symm

/-- The angular derivative of the unit normal lies in the screen. -/
theorem W_screen : P.W U p θ v ∈ P.screen U p θ := by
  have hq := mem_center hp θ
  have hN := LocalOptics.smooth_N (P := O)
  have hc := LocalMetric.dot_pair (P := P.localMetric θ) ϑ hN hN hq
  have h1 : EqOn (fun q => (P.localMetric θ).g q.1 ((O).N q) ((O).N q))
      (fun _ => (1:ℝ)) (P.patch θ).R := fun q hq => (LocalOptics.laws (P := O) hq).NN
  rw [Patch.dot_congr ϑ h1 hq,Patch.dot_const,h.dot_N hp θ v,h.optics_N θ hq] at hc
  change 0 = P.metric p (0,_) (0,_) + P.metric p (0,_) (0,_) at hc
  rw [P.slice_pair,P.slice_pair,angle_self,P.h_symm hp (P.W U p θ v)] at hc
  rw [Product.mem_screen]
  linarith

theorem dU_W : P.dU U p θ (P.Wfield U θ v p) = 0 := by
  have hw := h.L_pair hp θ (P.Wfield U θ v p)
  have hz : P.h p (P.V U p θ) (P.W U p θ v) = 0 := h.W_screen hp θ v
  rw [P.metric_apply,Product.L_eq] at hw
  refine (mul_eq_zero.mp (hw.symm.trans ?_)).resolve_left (h.b_pos hp θ).ne'
  simp [Product.Wfield,hz]

/-- The angular derivative of the phase is constant along the generator. -/
theorem along_f : P.along U p θ (fun q => P.f U q θ v) = 0 := by
  have hq := mem_center hp θ
  have h0 : EqOn (fun q => (O).D (O).u q ((O).L q)) (fun _ => (0:ℝ)) (P.patch θ).R :=
    fun q hq => by
      have hp := ((P.mem_patch θ).mp hq).1
      change (O).D (O).u q ((O).L q) = 0
      rw [h.optics_D θ hq,h.optics_L θ hq,h.dU_L hp,neg_zero]
  have hd := (Patch.dot_congr ϑ h0 hq).symm.trans
    (Patch.dot_along ϑ (O).smooth_u (LocalOptics.smooth_L (P := O)) hq)
  have h1 : (O).D (O).u (p,y₀) (P.Wfield U θ v p) = 0 := by
    rw [h.optics_D θ hq,angle_self,h.dU_W hp,neg_zero]
  have hf : (O).D (dot ϑ (O).u) (p,y₀) =
      -fderivWithin ℝ (fun q => P.f U q θ v) P.slab p := by
    rw [← fderivWithin_fun_neg (P.unique _ hp)]
    exact fderivWithin_congr (fun z hz => h.dot_u hz θ v) (h.dot_u hp θ v)
  rw [Patch.dot_const,h.dot_L hp θ v,h1,zero_add,h.optics_L θ hq,angle_self] at hd
  exact neg_eq_zero.mp (hd.trans (DFunLike.congr_fun hf (P.L U p θ))).symm

omit hp in
theorem smooth_k : (P.patch θ).Smooth fun q => ((O).jet q).k :=
  ((P.localMetric θ).smooth_metric.comp
    ((P.localMetric θ).smooth_cov (LocalOptics.smooth_Tq (P := O)))).neg

omit hp in
theorem smooth_jet_d : (P.patch θ).Smooth fun q => ((O).jet q).d :=
  ((h.smooth_k θ).apply₂ (LocalOptics.smooth_N (P := O)) (LocalOptics.smooth_N (P := O))).sub
    ((LocalOptics.smooth_logn (P := O)).D.apply (LocalOptics.smooth_N (P := O)))

/-- The angular derivative of the coefficient d. -/
theorem dot_d : dot ϑ (fun q => ((O).jet q).d) (p,y₀) =
    P.kappa U p θ (P.W U p θ v) + P.kappaBar U p θ (P.W U p θ v) := by
  have hq := mem_center hp θ
  have hN := LocalOptics.smooth_N (P := O)
  have hk := h.smooth_k θ
  have hk0 : dot ϑ (fun q => ((O).jet q).k) (p,y₀) = 0 :=
    Patch.dot_lift ϑ (fun z => -((P.metric z).comp (P.cov P.T z))) _
  have hn : (P.patch θ).Smooth ((O).D (O).logn) := (LocalOptics.smooth_logn (P := O)).D
  have hn0 : dot ϑ ((O).D (O).logn) (p,y₀) = 0 :=
    Patch.dot_lift ϑ (fun z => fderivWithin ℝ (fun q => Real.log (P.n q)) P.slab z) _
  have hd := Patch.dot_sub ϑ (hk.apply₂ hN hN) (hn.apply hN) hq
  rw [Patch.dot_apply₂ ϑ hk hN hN hq,Patch.dot_apply ϑ hn hN hq,hk0,hn0,h.dot_N hp θ v] at hd
  have hj := h.laws θ hp
  have hp' : (P.jet U p θ).proj (P.Wfield U θ v p) = P.Wfield U θ v p := by
    rw [P.jet_proj U θ hp]
    exact congrArg (fun X : Space => ((0:ℝ),X)) (Product.proj_screen (h.W_screen hp θ v))
  have hs : (P.jet U p θ).k (P.Wfield U θ v p) (P.jet U p θ).N =
      (P.jet U p θ).k (P.jet U p θ).N (P.Wfield U θ v p) :=
    hj.k_symm (by rw [← hp']; exact hj.T_pair _) hj.TN
  have hd' : dot ϑ (fun q => ((O).jet q).d) (p,y₀) =
      (P.jet U p θ).k (P.Wfield U θ v p) (P.jet U p θ).N +
        (P.jet U p θ).k (P.jet U p θ).N (P.Wfield U θ v p) -
        (P.jet U p θ).dn (P.Wfield U θ v p) := by
    refine hd.trans ?_
    rw [h.optics_jet θ hq,h.optics_N θ hq,angle_self]
    simp only [zero_apply,zero_add]
    rfl
  have h1 : P.kappa U p θ (P.W U p θ v) = (P.jet U p θ).k (P.jet U p θ).N (P.Wfield U θ v p) := by
    have he := P.jet_kappa U θ hp (P.Wfield U θ v p)
    rw [Jet.kappa_apply,hp'] at he
    exact he.symm
  have h2 : P.kappaBar U p θ (P.W U p θ v) =
      P.kappa U p θ (P.W U p θ v) - (P.jet U p θ).dn (P.Wfield U θ v p) := by
    have he := P.jet_U U θ hp (P.Wfield U θ v p)
    rw [Jet.U_apply,P.jet_kappa U θ hp,Jet.v_apply,hp'] at he
    exact he.symm
  rw [hd',hs,h2,h1]
  ring

omit v in
theorem along_logb : P.along U p θ (fun q => Real.log (P.b U q θ)) = -P.d U p θ := by
  have hg := (h.laws θ hp).generator.2
  rw [P.jet_d U θ hp] at hg
  exact hg

/-- The transport of the angular derivative of `log b`. -/
theorem along_q : P.along U p θ (fun q => P.q U q θ v) =
    -(P.zeta U p θ (P.W U p θ v) + P.kappaBar U p θ (P.W U p θ v)) := by
  have hq := mem_center hp θ
  have h0 : EqOn (fun q => (O).D (O).logb q ((O).L q)) (fun q => -((O).jet q).d) (P.patch θ).R :=
    fun q hq => by
      have hg := (LocalOptics.laws (P := O) hq).generator.2
      rw [LocalOptics.jet_L] at hg
      exact hg
  have hd := (Patch.dot_congr ϑ h0 hq).symm.trans (Patch.dot_along ϑ
    (LocalOptics.smooth_logb (P := O)) (LocalOptics.smooth_L (P := O)) hq)
  rw [Patch.dot_neg ϑ (h.smooth_jet_d θ) hq,h.dot_d hp θ v,h.dot_L hp θ v,h.optics_L θ hq,
    angle_self] at hd
  have h1 : (O).D (O).logb (p,y₀) (P.Wfield U θ v p) = P.dlogb U p θ (P.W U p θ v) := by
    have hj := congrArg Jet.db (h.optics_jet θ hq)
    rw [angle_self] at hj
    rw [Product.dlogb_apply,Product.proj_screen (h.W_screen hp θ v)]
    exact DFunLike.congr_fun hj _
  have h2 : (O).D (dot ϑ (O).logb) (p,y₀) = fderivWithin ℝ (fun q => P.q U q θ v) P.slab p :=
    fderivWithin_congr (fun z hz => h.dot_logb hz θ v) (h.dot_logb hp θ v)
  have h3 := hd.trans (congrArg₂ (· + ·) h1 (DFunLike.congr_fun h2 (P.L U p θ)))
  change _ = _ + P.along U p θ (fun q => P.q U q θ v) at h3
  rw [Product.zeta_apply]
  linarith

theorem proj_W : (P.jet U p θ).proj (P.Wfield U θ v p) = P.Wfield U θ v p := by
  rw [P.jet_proj U θ hp]
  exact congrArg (fun X : Space => ((0:ℝ),X)) (Product.proj_screen (h.W_screen hp θ v))

/-- The derivative of L in the screen direction `W_v`. -/
theorem horizontal_W : (P.jet U p θ).DL (P.Wfield U θ v p) =
    (0,P.sharp U p θ (P.chi U p θ (P.W U p θ v))) - P.kappa U p θ (P.W U p θ v) • P.L U p θ := by
  have hh := (h.laws θ hp).horizontal (P.Wfield U θ v p)
  have hs := h.jet_sharp hp θ (α := (P.jet U p θ).chi (P.Wfield U θ v p))
    (β := P.chi U p θ (P.W U p θ v)) (fun X => P.jet_chi U θ hp _ X) (h.chi_V_right hp θ _)
  have hk := P.jet_kappa U θ hp (P.Wfield U θ v p)
  exact ((congrArg (P.jet U p θ).DL (h.proj_W hp θ v)).symm.trans hh).trans
    (congrArg₂ (· - ·) hs (congrArg (· • P.L U p θ) hk))

theorem cov_dot : (P.localMetric θ).cov (dot ϑ (O).L) (p,y₀) = P.cov (P.Wfield U θ v) p := by
  have h1 : fderivWithin ℝ (fun z => dot ϑ (O).L (z,y₀)) P.slab p =
      fderivWithin ℝ (P.Wfield U θ v) P.slab p :=
    fderivWithin_congr (fun z hz => h.dot_L hz θ v) (h.dot_L hp θ v)
  rw [Product.cov_eq,Product.cov,Product.cov,h1,h.dot_L hp θ v]

omit v in
theorem cov_L : (P.localMetric θ).cov (O).L (p,y₀) = (P.jet U p θ).DL := by
  have hj := congrArg Jet.DL (h.optics_jet θ (mem_center hp θ))
  rw [angle_self] at hj
  exact hj

omit hp v in
theorem generator_eq : EqOn (fun q => (P.localMetric θ).cov (O).L q ((O).L q))
    (fun q => -(((O).jet q).d • (O).L q)) (P.patch θ).R := fun q hq => by
  have hg := (LocalOptics.laws (P := O) hq).generator.1
  rw [LocalOptics.jet_L,neg_smul] at hg
  exact hg

/-- The angular derivative of `D_LL = -dL`. -/
theorem dot_generator :
    -((P.kappa U p θ (P.W U p θ v) + P.kappaBar U p θ (P.W U p θ v)) • P.L U p θ +
      P.d U p θ • P.Wfield U θ v p) =
      (P.jet U p θ).DL (P.Wfield U θ v p) + P.cov (P.Wfield U θ v) p (P.L U p θ) := by
  have hq := mem_center hp θ
  have hL := LocalOptics.smooth_L (P := O)
  have h1 := (Patch.dot_congr ϑ (h.generator_eq θ) hq).symm.trans
    (LocalMetric.dot_cov (P := P.localMetric θ) ϑ hL hL hq)
  have h2 := (Patch.dot_neg ϑ ((h.smooth_jet_d θ).smul hL) hq).trans
    (congrArg Neg.neg (Patch.dot_smul ϑ (h.smooth_jet_d θ) hL hq))
  have h3 := h2.symm.trans h1
  rw [h.cov_dot hp θ v,h.cov_L hp θ,h.dot_d hp θ v,h.dot_L hp θ v,h.optics_L θ hq,
    h.optics_jet θ hq,angle_self,P.jet_d U θ hp] at h3
  exact h3

/-- The covariant derivative of `W_v` along the generator. -/
theorem along_W : P.cov (P.Wfield U θ v) p (P.L U p θ) =
    -(0,P.sharp U p θ (P.chi U p θ (P.W U p θ v))) - P.d U p θ • P.Wfield U θ v p -
      P.kappaBar U p θ (P.W U p θ v) • P.L U p θ := by
  have hg := h.dot_generator hp θ v
  rw [h.horizontal_W hp θ v] at hg
  generalize P.cov (P.Wfield U θ v) p (P.L U p θ) = A at hg ⊢
  generalize P.L U p θ = L at hg ⊢
  generalize ((0:ℝ),P.sharp U p θ (P.chi U p θ (P.W U p θ v))) = S at hg ⊢
  generalize P.Wfield U θ v p = W at hg ⊢
  rw [← sub_eq_iff_eq_add'.mpr hg]
  module

end Derivatives

/-- Lemma `st:fd119-1:ray-equations`. -/
theorem ray_equations (v : planeAt θ) :
    P.W U p θ v ∈ P.screen U p θ ∧
    P.along U p θ (fun q => U (q.1,q.2,θ)) = 0 ∧
    P.along U p θ (fun q => P.f U q θ v) = 0 ∧
    P.along U p θ (fun q => Real.log (P.b U q θ)) = -P.d U p θ ∧
    P.along U p θ (fun q => P.q U q θ v) =
      -(P.zeta U p θ + P.kappaBar U p θ) (P.W U p θ v) ∧
    P.cov (P.Wfield U θ v) p (P.L U p θ) =
      -(0,P.sharp U p θ (P.chi U p θ (P.W U p θ v))) - P.d U p θ • (0,P.W U p θ v) -
        P.kappaBar U p θ (P.W U p θ v) • P.L U p θ :=
  ⟨h.W_screen hp θ v,h.dU_L hp θ,h.along_f hp θ v,h.along_logb hp θ,h.along_q hp θ v,
    h.along_W hp θ v⟩

end Phase

end Curvature.Optical.NormalizedPhase
