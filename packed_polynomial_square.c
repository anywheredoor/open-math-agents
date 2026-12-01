#include <gmp.h>
#include <stddef.h>

int square_difference(const unsigned char *positive, const unsigned char *negative,
                      size_t input_size, unsigned char *output, size_t output_size) {
    mpz_t a, b;
    mpz_inits(a, b, NULL);
    mpz_import(a, input_size, -1, 1, 0, 0, positive);
    mpz_import(b, input_size, -1, 1, 0, 0, negative);
    mpz_sub(a, a, b);
    mpz_mul(a, a, a);
    size_t required = (mpz_sizeinbase(a, 2) + 7) / 8;
    if (required <= output_size) {
        mpz_export(output, NULL, -1, 1, 0, 0, a);
    }
    mpz_clears(a, b, NULL);
    return required <= output_size;
}
