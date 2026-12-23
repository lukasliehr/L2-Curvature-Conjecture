import Curvature.Recovery.CurlClasses

/-!
# Bounded lists of scalar generators

Definition `st:fd171-1:lists`. The class `𝓛_{N,b}(𝓔)` is `lists 𝓔 N b`, the sums of at most `N`
members of `𝓔` with real coefficients of modulus at most `b`. An array belongs to a class when each
of its entries does. The families `𝒟` and `𝒩` are `C.family divergence` and `C.family source`,
described row by row in `family_rows`, and the scalar families `𝒜, 𝒜₀, ℬ, 𝔞, ℱ` are the members
`space, time, conn, accel, curv` of `Connection.Family` with their operations `d` and `T`. This
module adds the family `𝒫` of the three product types, the coefficients of the spatial bracket and
of the spatial part of the time bracket, and the matrix `U = Π - A^μ A_μ`.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Mat Setting)

/-! ### Arrays -/

section Arrays

variable {M J : Type*} {S S' : Set (M → ℝ)} {N N' : ℕ} {b b' : ℝ}

/-- The class `𝓛_{N,b}(𝓔)`, written out. -/
theorem mem_lists {f : M → ℝ} : f ∈ lists S N b ↔
    ∃ r ≤ N, ∃ (c : Fin r → ℝ) (u : Fin r → M → ℝ), (∀ h, u h ∈ S) ∧ (∀ h, |c h| ≤ b) ∧
      f = fun p => ∑ h, c h * u h p := by
  have he (r : ℕ) (c : Fin r → ℝ) (u : Fin r → M → ℝ) :
      ∑ h, c h • u h = fun p => ∑ h, c h * u h p := by
    funext p
    rw [Finset.sum_apply]
    rfl
  exact ⟨fun ⟨r,c,u,hr,hc,hu,h⟩ => ⟨r,hr,c,u,hu,hc,h.trans (he r c u)⟩,
    fun ⟨r,hr,c,u,hu,hc,h⟩ => ⟨r,c,u,hr,hc,hu,h.trans (he r c u).symm⟩⟩

/-- An array belongs to `𝓛_{N,b}(𝓔)` when every entry does. -/
def ArrayLists (S : Set (M → ℝ)) (N : ℕ) (b : ℝ) (V : M → J → ℝ) : Prop :=
  ∀ j, (fun p => V p j) ∈ lists S N b

/-- A matrix function belongs to `𝓛_{N,b}(𝓔)` when every mixed entry does. -/
def MatrixLists (S : Set (M → ℝ)) (N : ℕ) (b : ℝ) (V : M → Mat) : Prop :=
  ∀ α β, (fun p => V p α β) ∈ lists S N b

theorem matrixLists_iff {V : M → Mat} :
    MatrixLists S N b V ↔ ArrayLists S N b fun p (a : Fin 4 × Fin 4) => V p a.1 a.2 :=
  ⟨fun h a => h a.1 a.2,fun h α β => h (α,β)⟩

theorem ArrayLists.mono {V : M → J → ℝ} (h : ArrayLists S N b V) (hS : S ⊆ S') (hN : N ≤ N')
    (hb : b ≤ b') : ArrayLists S' N' b' V := fun j => lists_mono hS hN hb (h j)

theorem MatrixLists.mono {V : M → Mat} (h : MatrixLists S N b V) (hS : S ⊆ S') (hN : N ≤ N')
    (hb : b ≤ b') : MatrixLists S' N' b' V := fun α β => lists_mono hS hN hb (h α β)

end Arrays

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Members of a class of smooth generators are smooth. -/
theorem lists_smooth {S : Set (M → ℝ)} (hS : ∀ u ∈ S, SmoothScalar I u) {N : ℕ} {b : ℝ}
    {f : M → ℝ} (h : f ∈ lists S N b) : SmoothScalar I f := by
  obtain ⟨r,-,c,u,hu,-,rfl⟩ := mem_lists.mp h
  exact SmoothScalar.sum _ fun h => (SmoothScalar.constant (c h)).mul (hS _ (hu h))

variable (C : Setting I g t)

/-! ### The products `𝒫` -/

/-- The entry `f_m = (A_m)^α_β` at a fixed pair of mixed positions. -/
def spatialEntry (α β : Fin 4) (m : Fin 3) (p : M) : ℝ := C.A m.succ p α β

/-- The family `𝒫`: for two pairs of mixed positions and all free spatial indices, the functions
`e_b (∑ f_m e_m g_l)`, `∑ (e_b f_m) e_m g_l` and `(e_b f_u) e_j g_l - (e_j f_u) e_b g_l`. -/
def nullProducts : Set (M → ℝ) :=
  {F | ∃ (α β γ δ : Fin 4) (b l : Fin 3), F = fun p =>
      C.d (fun q => ∑ m, spatialEntry C α β m q * C.d (spatialEntry C γ δ l) q m) p b} ∪
    {F | ∃ (α β γ δ : Fin 4) (b l : Fin 3), F = fun p =>
      ∑ m, C.d (spatialEntry C α β m) p b * C.d (spatialEntry C γ δ l) p m} ∪
    {F | ∃ (α β γ δ : Fin 4) (b j l u : Fin 3), F = fun p =>
      C.d (spatialEntry C α β u) p b * C.d (spatialEntry C γ δ l) p j -
        C.d (spatialEntry C α β u) p j * C.d (spatialEntry C γ δ l) p b}

theorem spatialEntry_mem (α β : Fin 4) (m : Fin 3) :
    spatialEntry C α β m ∈ C.family .space := by
  rw [C.family_space]
  exact ⟨m,α,β,rfl⟩

theorem spatialEntry_smooth (α β : Fin 4) (m : Fin 3) : SmoothScalar I (spatialEntry C α β m) :=
  C.smooth_A m.succ α β

theorem nullProducts_smooth {F : M → ℝ} (h : F ∈ nullProducts C) : SmoothScalar I F := by
  have hd {f : M → ℝ} (hf : SmoothScalar I f) (i : Fin 3) : SmoothScalar I fun p => C.d f p i :=
    hf.directional (C.smooth i.succ)
  have he := spatialEntry_smooth C
  rcases h with (⟨α,β,γ,δ,b,l,rfl⟩ | ⟨α,β,γ,δ,b,l,rfl⟩) | ⟨α,β,γ,δ,b,j,l,u,rfl⟩
  · exact hd (SmoothScalar.sum _ fun m => (he α β m).mul (hd (he γ δ l) m)) b
  · exact SmoothScalar.sum _ fun m => (hd (he α β m) b).mul (hd (he γ δ l) m)
  · exact ((hd (he α β u) b).mul (hd (he γ δ l) j)).sub ((hd (he α β u) j).mul (hd (he γ δ l) b))

/-! ### Bracket coefficients and the matrix `U` -/

/-- The coefficient `C_su^p = r_s^p_u - r_u^p_s` of the spatial bracket. -/
def spatialBracket (s u j : Fin 3) (p : M) : ℝ := C.r s p j u - C.r u p j s

/-- The spatial bracket `[e_s,e_u] = C_su^j e_j`. -/
theorem spatialBracket_frame (s u : Fin 3) (p : M) :
    VectorField.mlieBracket I (C.e s.succ) (C.e u.succ) p =
      ∑ j : Fin 3, spatialBracket C s u j p • C.e j.succ p := C.spatial_bracket s u p

/-- The time bracket `[T,e_l] = a_l T + R_l^j e_j`, where `R_l^j = k_lj + q^j_l` is `C.R l j`. -/
theorem timeBracket_frame (l : Fin 3) (p : M) :
    VectorField.mlieBracket I (C.e 0) (C.e l.succ) p =
      C.a l p • C.e 0 p + ∑ j : Fin 3, C.R l j p • C.e j.succ p := C.temporal_bracket l p

/-- The matrix `U = Π - A^μ A_μ`. -/
def reducedPotential (p : M) : Mat := C.Pi p - C.squareA p

theorem reducedPotential_smooth (α β : Fin 4) :
    SmoothScalar I fun p => reducedPotential C p α β :=
  (C.smooth_Pi α β).sub (C.smooth_squareA α β)

end Setting

end Curvature.Recovery
