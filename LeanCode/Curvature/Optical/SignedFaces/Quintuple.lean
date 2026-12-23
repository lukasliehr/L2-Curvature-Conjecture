import Curvature.Bel.Vacuum
import Curvature.Coulomb.Data.CurvatureSource
import Curvature.Optical.FixedFace.CurvatureSize
import Curvature.Optical.SignedFaces.Readers

/-!
# Orientation, curvature and observer lengths on the signed faces

The curvature of the closed product is a covariant tensor at every point, caps included. A
positive orthonormal screen frame `(E₁,E₂)` is a Lorentz orthonormal basis `(T,E₁,E₂,V)` in the
orientation of the adapted frame, which is the orientation of `(T,V,E₁,E₂)`. By vacuum the
curvature quintuple `(α,β,ρ,ς,β̲)` in such a frame satisfies the identities of
`st:mainresultpres:retained-null:algebra`. The scalars `ρ` and `ς` do not depend on the frame.
The length `|DX|` of `st:fd149-2:faces` uses the directions `L,E₁,E₂` and the observer metric
`h_T = g + 2T♭⊗T♭`.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Space Sphere)
open Bel.Null (axis incoming outgoing)
open ClosedData (times)
open Lapse (UniformProduct)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock)
open RaySup (strip)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "A₀" => 𝓘(ℝ,Event)

variable {S Λ : ℝ}

namespace Lapse.UniformProduct

variable (D : UniformProduct S Λ) (p : D.times × Space)

/-- The curvature `R(X,Y,Z,W)` of the closed product. At a cap it is computed from any smooth
extension of the metric. -/
def four : TangentSpace A p → TangentSpace A p → TangentSpace A p → TangentSpace A p → ℝ :=
  D.setting.metric.toSmoothMetric.four p

/-- The curvature as a covariant tensor. -/
def curvature : Tensor (TangentSpace A p) 0 4 :=
  letI := tangent_finite A p
  (Tensor.covariantEquiv (TangentSpace A p) 4).symm
    (D.setting.metric.toSmoothMetric.jet 0 p).toMultilinearMap

/-- The metric as a map to the dual space. -/
def flat : TangentSpace A p ≃ₗ[ℝ] Dual ℝ (TangentSpace A p) :=
  D.setting.metric.toSmoothMetric.flat p

/-- The orientation of the adapted frame. -/
def orientation : Orientation ℝ (TangentSpace A p) Slot := (D.setting.frame p).orientation

theorem curvature_value (x y z w : TangentSpace A p) :
    letI := tangent_finite A p
    Bel.value (D.curvature p) x y z w = D.four p x y z w := by
  letI := tangent_finite A p
  rw [Bel.value,curvature,LinearEquiv.apply_symm_apply]
  rfl

/-- By vacuum the curvature is a Weyl tensor at every point, caps included. -/
theorem weyl : letI := tangent_finite A p
    Bel.IsWeyl (D.flat p) (D.curvature p) := by
  letI := tangent_finite A p
  have hb : Observer.LorentzFrame (D.field p).toBilinForm (D.setting.frame p) 0 :=
    D.setting.orthonormal p
  refine Bel.isWeyl_of_entries (b := D.setting.frame p) hb ?_
  have he : Bel.entries (D.setting.frame p) (D.curvature p) = fun i j k l =>
      D.four p (D.setting.frame p i) (D.setting.frame p j) (D.setting.frame p k)
        (D.setting.frame p l) := by
    funext i j k l
    rw [Bel.entries_apply,D.curvature_value]
  rw [he]
  exact Bel.vacuum_entries D.setting.metric hb (D.setting_vacuum p)

theorem smooth_four {X Y Z W : ∀ p : D.times × Space, TangentSpace A p} (hX : SmoothField A X)
    (hY : SmoothField A Y) (hZ : SmoothField A Z) (hW : SmoothField A W) :
    SmoothScalar A fun p => D.four p (X p) (Y p) (Z p) (W p) :=
  Coulomb.four_smooth D.setting.metric.toSmoothMetric D.setting.atlas hX hY hZ hW

/-- The curvature of the open product. -/
theorem push_four (q : times 0 S × Space) (x y z w : TangentSpace A₀ q) :
    D.base.smooth.four q x y z w =
      D.four (D.inner q) (D.push q x) (D.push q y) (D.push q z) (D.push q w) := by
  refine (D.base.smooth.jet_map D.setting.metric.toSmoothMetric D.inner_etale.mdiff
    D.inner_etale.extensions D.inner_etale.dim (fun p u v => D.push_pair p u v) 0 q
      ![x,y,z,w]).trans ?_
  refine congrArg (D.setting.metric.toSmoothMetric.jet 0 (D.inner q)) ?_
  funext i
  fin_cases i <;> rfl

/-- The square `h_T(X,X)` for `h_T = g + 2T♭⊗T♭`. -/
def observer (x : TangentSpace A p) : ℝ := D.field p x x + 2 * D.field p (D.unit p) x ^ 2

/-- The square of the observer length in the adapted frame. -/
theorem observer_sum (x : TangentSpace A p) :
    D.observer p x = ∑ i, D.field p x (D.setting.e i p) ^ 2 := by
  have h : D.field p x x = ∑ i, Connection.sign i * D.field p x (D.setting.e i p) ^ 2 := by
    have hd := congrArg (D.field p x) (D.setting.decompose p x)
    rw [map_sum] at hd
    refine hd.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul,smul_eq_mul]
    ring
  have h₀ : D.field p (D.unit p) x = D.field p x (D.setting.e 0 p) := by
    rw [D.setting.e_zero]
    exact D.setting.metric.symm p _ _
  rw [observer,h,h₀,Fin.sum_univ_succ,Fin.sum_univ_succ (n := 3)]
  simp only [Connection.sign_zero,Connection.sign_succ,one_mul]
  ring

theorem observer_nonneg (x : TangentSpace A p) : 0 ≤ D.observer p x := by
  rw [D.observer_sum]
  positivity

end Lapse.UniformProduct

namespace SignedFaces

variable {D : UniformProduct S Λ} (W : SignedFaces D) (σ : Sign) (θ : Sphere)

/-- The curvature component `ρ = ¼R(B,L,B,L)`. -/
def rho (p : D.times × Space) : ℝ :=
  D.four p (W.B σ θ p) (W.L σ θ p) (W.B σ θ p) (W.L σ θ p) / 4

/-- The curvature component `ς = ¼(⋆R)(B,L,B,L)` in the orientation of the adapted frame. -/
def varsigma (p : D.times × Space) : ℝ :=
  letI := tangent_finite A p
  Bel.value (Bel.leftDual (D.flat p) (D.orientation p) (D.curvature p)) (W.B σ θ p) (W.L σ θ p)
    (W.B σ θ p) (W.L σ θ p) / 4

/-- A positive orthonormal screen frame `(E₁,E₂)`, written as the basis `(T,E₁,E₂,V)` in the
orientation of the adapted frame. -/
structure Oriented (p : D.times × Space) (e : Basis Slot ℝ (TangentSpace A p)) : Prop where
  lorentz : Observer.LorentzFrame (D.field p).toBilinForm e 0
  time : e 0 = D.unit p
  normal : e 3 = W.V σ θ p
  positive : e.orientation = D.orientation p

variable {W σ θ} {p : D.times × Space} {e : Basis Slot ℝ (TangentSpace A p)}

theorem Oriented.L (h : W.Oriented σ θ p e) : outgoing e = W.L σ θ p :=
  congrArg₂ (· + ·) h.time h.normal

theorem Oriented.B (h : W.Oriented σ θ p e) : incoming e = W.B σ θ p :=
  congrArg₂ (· - ·) h.time h.normal

/-- The basis `(T,V,E₁,E₂)` has positive unit volume. -/
theorem Oriented.volume (h : W.Oriented σ θ p e) :
    Bel.volume (D.flat p) (D.orientation p) ![D.unit p,W.V σ θ p,axis e 0,axis e 1] = 1 := by
  have := ScreenAlgebra.epsilon_eq (L := D.flat p) h.lorentz h.positive 0 1
  rw [ScreenAlgebra.epsilon,h.time,h.normal] at this
  exact this

/-- Conversely positive unit volume of `(T,V,E₁,E₂)` fixes the orientation. -/
theorem Oriented.of_volume (hb : Observer.LorentzFrame (D.field p).toBilinForm e 0)
    (h₀ : e 0 = D.unit p) (h₃ : e 3 = W.V σ θ p)
    (hv : Bel.volume (D.flat p) (D.orientation p) ![D.unit p,W.V σ θ p,axis e 0,axis e 1] = 1) :
    W.Oriented σ θ p e := by
  refine ⟨hb,h₀,h₃,ScreenAlgebra.orientation (L := D.flat p) hb ?_⟩
  rw [h₀,h₃]
  exact hv

/-- The two middle vectors are an orthonormal basis of the screen `ker dt ∩ ker dU`. -/
theorem Oriented.frame (h : W.Oriented σ θ p e) : W.Frame σ θ p (axis e) := by
  have he (i j : Slot) : D.field p (e i) (e j) = if i = j then if i = 0 then -1 else 1 else 0 :=
    h.lorentz i j
  have ht (a : Fin 2) : mvfderiv A (cutClock D.times) p (axis e a) = 0 := by
    have h₀ : D.field p (D.unit p) (axis e a) = 0 := by
      rw [← h.time,axis,he,if_neg (Ne.symm (Fin.succ_ne_zero _))]
    exact (Dispersive.time_perp_iff D.temporal p _).mp h₀
  refine ⟨fun a b => ?_,ht,fun a => ?_⟩
  · rw [axis,axis,he,if_neg (Fin.succ_ne_zero _)]
    simp only [Fin.succ_inj,Fin.castSucc_inj]
  · have hd := (W.U_phase σ).deriv_spatial D.temporal (θ := θ) (ht a)
    have hn : D.field p ((W.U_phase σ).N p θ) (axis e a) = 0 := by
      change D.field p (W.V σ θ p) (axis e a) = 0
      rw [← h.normal,axis,he,if_neg]
      fin_cases a <;> decide
    rw [hd,hn,mul_zero]

variable (W σ θ p)

/-- Every point has a positive orthonormal screen frame. -/
theorem exists_oriented : ∃ e, W.Oriented σ θ p e := by
  obtain ⟨f,hf⟩ := W.exists_frame σ θ p
  let F : Slot → TangentSpace A p := ![D.unit p,f 0,f 1,W.V σ θ p]
  have hs := slice_ortho hf
  have ht (a : Fin 3) : D.field p (D.unit p) ((Fin.cons (W.V σ θ p) f : Fin 3 → _) a) = 0 :=
    (Dispersive.time_perp_iff D.temporal p _).mpr (slice_time hf a)
  have ht' (a : Fin 3) : D.field p ((Fin.cons (W.V σ θ p) f : Fin 3 → _) a) (D.unit p) = 0 :=
    (D.setting.metric.symm p _ _).trans (ht a)
  have hu : D.field p (D.unit p) (D.unit p) = -1 := by
    have h := D.setting.gram p 0 0
    rw [D.setting.e_zero] at h
    exact h
  have hF (i j : Slot) : D.field p (F i) (F j) =
      if i = j then if i = 0 then -1 else 1 else 0 := by
    fin_cases i <;> fin_cases j
    · exact hu
    · exact ht 1
    · exact ht 2
    · exact ht 0
    · exact ht' 1
    · exact hs 1 1
    · exact hs 1 2
    · exact hs 1 0
    · exact ht' 2
    · exact hs 2 1
    · exact hs 2 2
    · exact hs 2 0
    · exact ht' 0
    · exact hs 0 1
    · exact hs 0 2
    · exact hs 0 0
  have hl : LinearIndependent ℝ F := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have hi := congrArg (D.field p (F i)) hc
    simp only [map_sum,map_smul,smul_eq_mul,hF,mul_ite,mul_zero,Fintype.sum_ite_eq,map_zero] at hi
    split_ifs at hi <;> simpa using hi
  let c : Basis Slot ℝ (TangentSpace A p) := basisOfLinearIndependentOfCardEqFinrank hl
    ((Fintype.card_fin 4).trans D.setting.dim.symm)
  have hc : ⇑c = F := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hb : Observer.LorentzFrame (D.field p).toBilinForm c 0 := by
    intro i j
    rw [hc]
    exact hF i j
  obtain ⟨e,he,h₀,h₃,ho⟩ := GoodRows.exists_oriented hb (D.orientation p)
  exact ⟨e,he,h₀.trans (congrFun hc 0),h₃.trans (congrFun hc 3),ho⟩

variable {W σ θ p}

/-- The curvature quintuple in a positive frame satisfies the identities of
`st:mainresultpres:retained-null:algebra`, at every point including the caps. -/
theorem Oriented.identities (h : W.Oriented σ θ p e) : letI := tangent_finite A p
    ScreenAlgebra.Identities (D.flat p) (D.orientation p) e (D.curvature p) := by
  letI := tangent_finite A p
  exact ScreenAlgebra.identities (D.weyl p) h.lorentz h.positive

/-- The scalars of the quintuple do not depend on the frame. -/
theorem Oriented.scalars (h : W.Oriented σ θ p e) : letI := tangent_finite A p
    Bel.Null.rho e (D.curvature p) = W.rho σ θ p ∧
      Bel.Null.sigma e (D.curvature p) (D.flat p) (D.orientation p) = W.varsigma σ θ p := by
  letI := tangent_finite A p
  constructor
  · rw [Bel.Null.rho,h.L,h.B,D.curvature_value,rho]
    ring
  · rw [Bel.Null.sigma,Bel.Null.rho,h.L,h.B,varsigma]
    ring

/-- The five sizes of the quintuple do not depend on the positive frame. -/
theorem Oriented.sizes {e' : Basis Slot ℝ (TangentSpace A p)} (h : W.Oriented σ θ p e)
    (h' : W.Oriented σ θ p e') : letI := tangent_finite A p
    GoodRows.sizes e (D.flat p) (D.curvature p) =
      GoodRows.sizes e' (D.flat p) (D.curvature p) := by
  letI := tangent_finite A p
  exact GoodRows.sizes_congr (D.weyl p) h.lorentz h'.lorentz (h.time.trans h'.time.symm)
    (h.normal.trans h'.normal.symm)

variable (W σ θ)

theorem smooth_rho : SmoothScalar A (W.rho σ θ) := by
  have h := D.smooth_four (W.smooth_B σ θ) (W.smooth_L σ θ) (W.smooth_B σ θ) (W.smooth_L σ θ)
  have he : W.rho σ θ = fun p => (1/4 : ℝ) *
      D.four p (W.B σ θ p) (W.L σ θ p) (W.B σ θ p) (W.L σ θ p) := funext fun p => by
    rw [rho]
    ring
  rw [he]
  exact (SmoothScalar.constant _).mul h

/-- In the open product `ρ` is the curvature component of the normal optical function. -/
theorem inner_rho (q : times 0 S × Space) :
    (W.optical σ θ).rho q = W.rho σ θ (D.inner q) := by
  change D.base.smooth.four q ((W.optical σ θ).B q) ((W.optical σ θ).L q) ((W.optical σ θ).B q)
    ((W.optical σ θ).L q) / 4 = _
  rw [D.push_four,W.inner_B,W.inner_L]
  rfl

/-- The curvature component `nρ` of the trace record is the closed one, caps included. -/
theorem FaceChart.read_rho {v K K' : ℝ} (C : FaceChart W σ θ v K) (hK : K ≤ K') (h₂ : 2 ≤ K') :
    EqOn (C.traces hK h₂).rhoN (fun z => lapse A D.field (cutClock D.times) (C.Φ z) *
      W.rho σ θ (C.Φ z)) (strip S) := by
  refine C.read_eq hK h₂ (w := fun p => lapse A D.field (cutClock D.times) p * W.rho σ θ p)
    (fun q => ?_) (D.temporal.lapse_continuous.mul
      (Coarea.scalar_contMDiff (W.smooth_rho σ θ)).continuous)
  exact congrArg₂ (· * ·) (D.lapse_eq (D.inner q)).symm (W.inner_rho σ θ q)

/-- The length `|DX|` with the directions `L,E₁,E₂` and the observer metric on values. -/
def derivativeSize (X : ∀ p : D.times × Space, TangentSpace A p) (p : D.times × Space) : ℝ :=
  √(D.observer p (D.nabla X p (W.L σ θ p)) +
    ∑ i, D.observer p (D.nabla X p (W.screenE σ θ i p)))

/-- Any orthonormal basis of the screen computes the length `|DX|`. -/
theorem derivativeSize_frame (X : ∀ p : D.times × Space, TangentSpace A p)
    {f : Fin 2 → TangentSpace A p} (hf : W.Frame σ θ p f) :
    W.derivativeSize σ θ X p ^ 2 = D.observer p (D.nabla X p (W.L σ θ p)) +
      ∑ a, D.observer p (D.nabla X p (f a)) := by
  let K : LinearMap.BilinForm ℝ (TangentSpace A p) := (D.field p).toBilinForm +
    (2 : ℝ) • (LinearMap.mul ℝ ℝ).compl₁₂ (D.field p (D.unit p)).toLinearMap
      (D.field p (D.unit p)).toLinearMap
  have hK (x : TangentSpace A p) : D.observer p x = K x x := by
    change _ = D.field p x x + 2 * (D.field p (D.unit p) x * D.field p (D.unit p) x)
    rw [Lapse.UniformProduct.observer,sq]
  have ht := frame_trace hf (K.compl₁₂ (D.nabla X p).toLinearMap (D.nabla X p).toLinearMap)
  have he : ∑ i, D.observer p (D.nabla X p (W.screenE σ θ i p)) =
      ∑ a, D.observer p (D.nabla X p (f a)) := by
    simp only [hK]
    exact ht
  have h₀ (x : TangentSpace A p) : 0 ≤ D.observer p x := D.observer_nonneg p x
  rw [derivativeSize,Real.sq_sqrt (add_nonneg (h₀ _) (Finset.sum_nonneg fun _ _ => h₀ _)),he]

end SignedFaces

end Curvature.Optical
