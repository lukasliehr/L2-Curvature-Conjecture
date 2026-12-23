import Curvature.LowReference.LabelTransport.Fields

/-!
# The pointwise transport of the wave integrand

For Lemma `st:fd180-6:transport`. At a point q of the common spacetime `v^q_{σ,ω}(q) = κ u_{σ,ω}(q)`
with `κ = qσ`, `e^q_μ = s_μ e_μ` and `q(τ-r_γ) = t-s_γ`. If the radial representative of the export
is `P^q(γ,ω,v) = δ 𝒞_κ G(γ,ω,κv)`, then the integrand of the export is `δ s_μ 𝒞_κ` of the integrand
of the product, and `V^q = δ V`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology ComplexConjugate
noncomputable section

namespace Curvature.LowReference.LabelTransport

open Angular (Space Sphere σ)
open Connection.Words (composite composite_smooth)
open Export (frameSign frameSign_square)
open Initial.Annulus (Parameters)
open Registration (UnitCoefficient UnitSlab)
open Registration.Prefix (Labels.Γ Labels.branch Labels.clock_mask Labels.sign Labels.signed
  Labels.sources Labels.time Labels.ν)
open Registration.UnitTime (sign)
open Selected (BufferNumbers SelectedProduct)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4

universe u

/-! ### Entries of ordered words -/

section Entries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- An entry of a word of matrices is the word of the entry. -/
theorem word_entry (e : Fin 3 → ∀ p : M, TangentSpace I p) (W : List (Fin 3))
    (U : M → Connection.Mat) (α β : Fin 4) :
    (fun p => Connection.word I (W.map e) U p α β) = composite I e W fun p => U p α β := by
  induction W with
  | nil => rfl
  | cons i W ih => exact congrArg (Connection.D I (e i)) ih

theorem word_family (e : Fin 3 → ∀ p : M, TangentSpace I p) {j : ℕ} (w : Fin j → Fin 3)
    (U : M → Connection.Mat) (α β : Fin 4) :
    (fun p => Connection.word I (List.ofFn fun i => e (w i)) U p α β) =
      composite I e (List.ofFn w) fun p => U p α β := by
  rw [← word_entry,List.map_ofFn]
  rfl

end Entries

/-- The entries of a unit slab are smooth. -/
theorem entry_smooth {terminal : Bool} (S : UnitSlab.{u} terminal) {j : ℕ} (w : Fin j → Fin 3)
    (l : Fin 3) (α β : Fin 4) : SmoothScalar A₄ (entry S w l α β) := by
  have h : entry S w l α β = composite A₄ (fun i : Fin 3 => S.C.e i.succ) (List.ofFn w)
      fun p => S.potential.B l p α β :=
    word_family (fun i => S.C.e i.succ) w (S.potential.B l) α β
  rw [h]
  exact composite_smooth (fun i : Fin 3 => S.C.smooth i.succ) _ (S.potential.smooth l α β)

section Product

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P} (R : SelectedProduct.{u} N D 1)
    (b : Bool)

/-- `V^q = δ V` at every point. -/
theorem entry_transport {j : ℕ} (w : Fin j → Fin 3) (l : Fin 3) (α β : Fin 4) :
    entry (R.exported b) w l α β =
      fun q => frameSign b α * frameSign b β * productEntry R w l α β q := by
  funext q
  have he : (List.ofFn fun i => (R.exported b).C.e (w i).succ) =
      List.ofFn fun i => R.slab.e (w i).succ :=
    congrArg List.ofFn (funext fun i => R.exported_orientation b |>.1 (w i))
  have h₁ : entry (R.exported b) w l α β q = Connection.word A₄
      (List.ofFn fun i => R.slab.e (w i).succ) (R.exported b |>.potential.B l) q α β :=
    congrArg (fun L => Connection.word A₄ L ((R.exported b).potential.B l) q α β) he
  refine h₁.trans ?_
  refine (congrFun (congrFun (Export.flip_word b (List.ofFn fun i => R.slab.e (w i).succ)
    (R.forwardPotential.B l) q) α) β).trans ?_
  exact Export.flip_entry b _ α β

theorem productEntry_smooth {j : ℕ} (w : Fin j → Fin 3) (l : Fin 3) (α β : Fin 4) :
    SmoothScalar A₄ (productEntry R w l α β) := by
  have h : productEntry R w l α β = composite A₄ (fun i : Fin 3 => R.slab.e i.succ) (List.ofFn w)
      fun p => R.forwardPotential.B l p α β :=
    word_family (fun i => R.slab.e i.succ) w (R.forwardPotential.B l) α β
  rw [h]
  exact composite_smooth (fun i : Fin 3 => R.slab.setting.smooth i.succ) _
    (R.forwardPotential.smooth l α β)

/-- `e_μ^q V^q = s_μ δ e_μ V`. -/
theorem entry_derivative {j : ℕ} (w : Fin j → Fin 3) (l : Fin 3) (α β μ : Fin 4) (q : R.M) :
    Connection.D A₄ ((R.exported b).C.e μ) (entry (R.exported b) w l α β) q =
      frameSign b α * frameSign b β * frameSign b μ *
        Connection.D A₄ (R.slab.e μ) (productEntry R w l α β) q := by
  have hs := (Coarea.scalar_contMDiff (productEntry_smooth R w l α β)).mdifferentiable (by simp) q
  have h₁ : mvfderiv A₄ (entry (R.exported b) w l α β) q =
      (frameSign b α * frameSign b β) • mvfderiv A₄ (productEntry R w l α β) q :=
    (congrArg (fun f => mvfderiv A₄ f q) (entry_transport R b w l α β)).trans
      (Coarea.mvfderiv_scale _ hs)
  refine (DFunLike.congr h₁ (R.exportSetting_frame b μ q)).trans ?_
  exact (Selected.scaled_pair _ _ _ _).trans (mul_assoc _ _ _).symm

/-- The two exported phases are indexed by the sign of the label. -/
theorem exportedPhases_branch (γ : Labels.Γ) :
    R.exportedPhases b (Labels.branch γ) = R.exportedPhase b (signOf γ) := by
  have h : Labels.branch γ = 0 ∨ Labels.branch γ = 1 := by
    rcases Labels.branch γ with ⟨_ | _ | n,hn⟩
    · exact .inl rfl
    · exact .inr rfl
    · omega
  rcases h with h | h
  · have hs : signOf γ = Optical.NormalData.plus := Subtype.ext (by
      change (if Labels.branch γ = 0 then (1:ℝ) else -1) = 1
      rw [if_pos h])
    rw [h,hs]
    rfl
  · have hs : signOf γ = Optical.NormalData.minus := Subtype.ext (by
      change (if Labels.branch γ = 0 then (1:ℝ) else -1) = -1
      rw [if_neg (by rw [h]; decide)])
    rw [h,hs]
    rfl

/-- `κ² = 1` for `κ = qσ_γ`. -/
theorem kappa_square (γ : Labels.Γ) :
    sign b * Labels.sign γ * (sign b * Labels.sign γ) = 1 :=
  Selected.factor_square b (signOf γ)

theorem kappa_cases (γ : Labels.Γ) :
    sign b * Labels.sign γ = -1 ∨ sign b * Labels.sign γ = 1 :=
  (mul_self_eq_one_iff.mp (kappa_square b γ)).symm

theorem phase_value (γ : Labels.Γ) (θ : Sphere) (q : R.M) :
    (R.exportedPhases b (Labels.branch γ)).u θ q =
      sign b * Labels.sign γ * R.spacePhases.u (signOf γ) (q,θ) := by
  rw [exportedPhases_branch]
  rfl

theorem phase_derivative (γ : Labels.Γ) (θ : Sphere) (μ : Fin 4) (q : R.M) :
    Connection.D A₄ ((R.exported b).C.e μ) ((R.exportedPhases b (Labels.branch γ)).u θ) q =
      sign b * Labels.sign γ * (frameSign b μ *
        Connection.D A₄ (R.slab.e μ) (fun q => R.spacePhases.u (signOf γ) (q,θ)) q) := by
  have hu := (R.spacePhases.signed (signOf γ) θ).smooth_u.mdifferentiable q
  have h₁ : mvfderiv A₄ ((R.exportedPhases b (Labels.branch γ)).u θ) q =
      (sign b * Labels.sign γ) • mvfderiv A₄ (fun q => R.spacePhases.u (signOf γ) (q,θ)) q :=
    (congrArg (fun f => mvfderiv A₄ f q) (funext fun q => phase_value R b γ θ q)).trans
      (Coarea.mvfderiv_scale _ hu)
  exact (DFunLike.congr h₁ (R.exportSetting_frame b μ q)).trans (Selected.scaled_pair _ _ _ _)

/-- The mask `q(τ - r_γ) ≥ 0` of the export is the mask `t ≥ s_γ` of the product. -/
theorem mask_iff (γ : Labels.Γ) (q : R.M) :
    (R.exported b).τ q ∈ (Labels.sources (R.exportedPhases b)).cut γ ↔
      (Labels.time γ).val ≤ R.t q :=
  Labels.clock_mask b γ ⟨R.t q,(R.product_identities.1 q).1⟩

/-- The integrand of the export is `δ s_μ 𝒞_κ` of the integrand of the product. -/
theorem field_transport (Q : UnitCoefficient (Labels.sources (R.exportedPhases b)))
    {G : Labels.Γ × (Sphere × ℝ) → ℂ} {δ : ℝ} {γ : Labels.Γ} {θ : Sphere}
    (h : ∀ v, Q.profile.fibre (γ,θ) v = δ * conjugate (sign b * Labels.sign γ)
      (G (γ,(θ,sign b * Labels.sign γ * v)))) (μ : Fin 4) (q : R.M) :
    Q.field μ (γ,θ) q = ((δ * frameSign b μ : ℝ) : ℂ) *
      conjugate (sign b * Labels.sign γ) (branch R G μ q (γ,θ)) := by
  by_cases hm : (Labels.time γ).val ≤ R.t q
  · have h₁ : Q.field μ (γ,θ) q = Complex.I * (Connection.D A₄ ((R.exported b).C.e μ)
        ((R.exportedPhases b (Labels.branch γ)).u θ) q : ℂ) *
          Q.profile.fibre (γ,θ) ((R.exportedPhases b (Labels.branch γ)).u θ q) :=
      indicator_of_mem (show q ∈ (R.exported b).τ ⁻¹' _ from (mask_iff R b γ q).mpr hm) _
    have h₂ : branch R G μ q (γ,θ) = Complex.I * (Connection.D A₄ (R.slab.e μ)
        (fun q => R.spacePhases.u (signOf γ) (q,θ)) q : ℂ) *
          G (γ,(θ,R.spacePhases.u (signOf γ) (q,θ))) := if_pos hm
    have h₅ : sign b * Labels.sign γ *
        (sign b * Labels.sign γ * R.spacePhases.u (signOf γ) (q,θ)) =
          R.spacePhases.u (signOf γ) (q,θ) := by
      rw [← mul_assoc,kappa_square,one_mul]
    rw [h₁,h₂,phase_derivative,phase_value,h,h₅]
    have h₃ := conjugate_factor (kappa_cases b γ) (Connection.D A₄ (R.slab.e μ)
      (fun q => R.spacePhases.u (signOf γ) (q,θ)) q) (G (γ,(θ,R.spacePhases.u (signOf γ) (q,θ))))
    have h₄ : ((sign b * Labels.sign γ : ℝ) : ℂ) * ((sign b * Labels.sign γ : ℝ) : ℂ) = 1 := by
      exact_mod_cast kappa_square b γ
    generalize sign b * Labels.sign γ = κ at h₃ h₄ ⊢
    generalize conjugate κ (G (γ,(θ,R.spacePhases.u (signOf γ) (q,θ)))) = x at h₃ ⊢
    push_cast
    linear_combination (κ * δ * frameSign b μ : ℂ) * h₃ + (δ * frameSign b μ *
      conjugate κ (Complex.I * (Connection.D A₄ (R.slab.e μ)
        (fun q => R.spacePhases.u (signOf γ) (q,θ)) q : ℂ) *
          G (γ,(θ,R.spacePhases.u (signOf γ) (q,θ)))) : ℂ) * h₄
  · have h₁ : Q.field μ (γ,θ) q = 0 :=
      indicator_of_notMem (show q ∉ (R.exported b).τ ⁻¹' _ from
        fun h => hm ((mask_iff R b γ q).mp h)) _
    have h₂ : branch R G μ q (γ,θ) = 0 := if_neg hm
    rw [h₁,h₂,conjugate_zero,mul_zero]

end Product

end Curvature.LowReference.LabelTransport
